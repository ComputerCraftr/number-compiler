(* Each singleton join and zero-filtered receiver row is checked by the
   kernel. The cache key is the complete literal receiver lookup request. *)
structure Comma_B32_Raw_Join_Cells =
struct
  fun make_with_receipts ctxt session receipts =
    let
      val natT = @{typ nat}
      val rowT = @{typ comma_guarded_row}
      fun nat n = HOLogic.mk_number natT n
      fun number t = (case try HOLogic.dest_number t of SOME (typ,n) =>
        if typ = natT andalso n >= 0 then SOME n else NONE | NONE => NONE)
      fun closed term = null (Term.add_frees term []) andalso null (Term.add_vars term [])
        andalso not (Term.is_open term)
      fun transfer fact =
        let val fact' = Thm.transfer (Proof_Context.theory_of ctxt) fact
            val lhs = Thm.term_of (Thm.lhs_of fact')
            val rhs = Thm.term_of (Thm.rhs_of fact')
            val _ = if closed lhs andalso closed rhs andalso null (Thm.hyps_of fact') andalso
              Thm.nprems_of fact' = 0 andalso null (Thm.tpairs_of fact') then ()
              else error "conditional or open ledger equation"
        in (lhs,fact') end
      val ledger = fold (fn fact => fn table =>
        let val (lhs,checked) = transfer fact
        in case Termtab.lookup table lhs of NONE => Termtab.update (lhs,checked) table
          | SOME prior => if Thm.prop_of prior aconv Thm.prop_of checked then table
            else error "conflicting exact ledger equations" end) receipts Termtab.empty
      val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val and_head = Term.head_of @{term "a AND b :: nat"}
      val rotate_head = @{term comma_rotate_phase}
      fun new_packed_stages () = Comma_Proof_Profile.make_stage_totals "raw_packed"
        ["rotation", "intersection"]
      val packed_stages = Unsynchronized.ref (new_packed_stages ())
      val packed = Simplifier.make_simproc ctxt
        {name="comma_raw_join_packed",kind=Simplifier.Simproc,
         lhss=map (Term.map_aterms (fn Free (name,typ) => Var ((name,0),typ) | atom => atom))
           [@{term "a AND b :: nat"},@{term "comma_rotate_phase a b"}],
         proc=fn _ => fn _ => fn ct =>
           (case strip_comb (Thm.term_of ct) of
             (head,[a,b]) => (case (number a,number b) of
               (SOME shift,SOME _) => if head = and_head then SOME (Comma_Proof_Profile.time_stage (!packed_stages) "intersection"
                   (fn () => #theorem (#mask_and masks a b)))
                 else if head = rotate_head then SOME (Comma_Proof_Profile.time_stage (!packed_stages) "rotation"
                   (fn () => case Termtab.lookup ledger (Thm.term_of ct) of
                      SOME fact => fact | NONE => #theorem (#mask_rotate masks shift b))) else NONE
             | _ => NONE)
           | _ => NONE), identifier=[]}
      val lookup_context = arithmetic |> Simplifier.add_simps
        @{thms comma_sparse_receive_def list.size nth_Cons' nth_Cons_0}
      val raw_context = arithmetic |> Simplifier.add_proc packed |> Simplifier.add_simps
        @{thms comma_sparse_receiver_nil comma_sparse_receiver_cons comma_sparse_join_nil
          comma_sparse_join_live comma_sparse_join_invalid comma_sparse_full_join_stop
          comma_guard_lift_stop.simps list.map append.simps}
      val lookups = Unsynchronized.ref (Termtab.empty : thm Termtab.table)
      val lookup_hits = Unsynchronized.ref 0
      val lookup_misses = Unsynchronized.ref 0
      fun exact label request theorem =
        if Thm.term_of (Thm.lhs_of theorem) aconv request andalso
          null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
          null (Thm.tpairs_of theorem) then theorem else error (label ^ " changed exact request")
      (* Keep receiver row heads opaque while proving the length and each
         selected nth; only the selected literal spine is traversed. *)
      val length_facts = Unsynchronized.ref (Termtab.empty : thm Termtab.table)
      fun length_fact rows =
        (case Termtab.lookup (!length_facts) rows of SOME fact => fact
        | NONE => let
            val length_term = Const (@{const_name size}, fastype_of rows --> natT) $ rows
            val spine = Comma_Selected_List_Conversion.literal_length_conversion (fn () => ())
              (Thm.cterm_of ctxt length_term)
            val fact = Thm.transitive spine (Simplifier.rewrite arithmetic (Thm.rhs_of spine))
            val _ = length_facts := Termtab.update (rows, fact) (!length_facts)
          in fact end)
      fun selected_nth ct =
        let
          val normalized = Conv.arg_conv (Simplifier.rewrite arithmetic) ct
          val step = Conv.rewr_conv (@{thm nth_Cons'} RS @{thm eq_reflection}) (Thm.rhs_of normalized)
          val test = Conv.fun_conv (Conv.fun_conv (Conv.arg_conv (Simplifier.rewrite arithmetic)))
            (Thm.rhs_of step)
          val branch = (Conv.rewr_conv (@{thm if_True} RS @{thm eq_reflection}) else_conv
            Conv.rewr_conv (@{thm if_False} RS @{thm eq_reflection})) (Thm.rhs_of test)
          val prefix = Thm.transitive normalized (Thm.transitive step (Thm.transitive test branch))
        in if Term.head_of (Thm.term_of (Thm.rhs_of prefix)) = @{term "nth :: comma_guarded_row list \<Rightarrow> nat \<Rightarrow> comma_guarded_row"}
          then Thm.transitive prefix (selected_nth (Thm.rhs_of prefix)) else prefix end
      fun selected_lookup receiver child =
        let
          val rows = (case receiver of Const (name,_) $ xs =>
            if name = @{const_name comma_sparse_receive} then xs else error "foreign receiver"
            | _ => error "foreign receiver")
          val request = receiver $ child
          val definition = Conv.rewr_conv (@{thm comma_sparse_receive_def} RS @{thm eq_reflection})
            (Thm.cterm_of ctxt request)
          val condition = Conv.fun_conv (Conv.fun_conv (Conv.arg_conv
            (fn ct => let
              val length_rewrite = Conv.arg_conv (Conv.rewr_conv (length_fact rows)) ct
              in Thm.transitive length_rewrite (Simplifier.rewrite arithmetic (Thm.rhs_of length_rewrite)) end)))
            (Thm.rhs_of definition)
          val branch = (Conv.rewr_conv (@{thm if_True} RS @{thm eq_reflection}) else_conv
            Conv.rewr_conv (@{thm if_False} RS @{thm eq_reflection})) (Thm.rhs_of condition)
          val prefix = Thm.transitive definition (Thm.transitive condition branch)
          val rhs = Thm.term_of (Thm.rhs_of prefix)
        in if Term.head_of rhs = @{term "nth :: comma_guarded_row list \<Rightarrow> nat \<Rightarrow> comma_guarded_row"}
          then Thm.transitive prefix (selected_nth (Thm.rhs_of prefix))
          else Simplifier.rewrite lookup_context (Thm.cterm_of ctxt request) end
      fun lookup cid timed parent receiver child =
        let val request = receiver $ child
        in case (case Termtab.lookup ledger request of SOME fact => SOME fact
          | NONE => Termtab.lookup (!lookups) request) of
          SOME fact => (lookup_hits := !lookup_hits + 1; exact "receiver lookup" request fact)
        | NONE => let
            val fact = Comma_Proof_Profile.detail_scope session "sparse-cell-join" (SOME cid) parent
              "receiver-lookup" (fn _ => timed "lookup" (fn () =>
                selected_lookup receiver child)) |> exact "receiver lookup" request
            val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact)))
            val _ = lookups := Termtab.update (request,fact) (!lookups)
            val _ = lookup_misses := !lookup_misses + 1
          in fact end end
      fun issue_using cid span left receivers validation_rows =
        Comma_Proof_Profile.semantic_scope session "sparse-cell-join" (SOME cid) NONE
          "raw-cell-join" (fn parent => let
            val stages = Comma_Proof_Profile.make_stage_totals "raw_join_cells"
              ["lookup", "singleton", "assembly", "compact"]
            fun timed stage work = Comma_Proof_Profile.time_stage stages stage work
            val _ = packed_stages := new_packed_stages ()
            val initial_hits = !lookup_hits
            val initial_misses = !lookup_misses
            val initial_packed = #packed_stats masks ()
            val inputs = HOLogic.dest_list left
            val _ = if length (HOLogic.dest_list validation_rows) = 46 then () else error "raw join needs 46 receivers"
            val _ = Comma_Proof_Profile.report ("raw cell join class=" ^ Int.toString cid ^
              " input_cells=" ^ Int.toString (length inputs))
            val receiver = @{term comma_sparse_receive} $ receivers
            val join = @{term comma_guarded_decade_join} $ nat span
            val append = Term.head_of @{term "(xs::comma_guarded_row) @ ys"}
            fun one index cell =
              Comma_Proof_Profile.detail_scope session "sparse-cell-join" (SOME cid) parent
                "singleton-receiver" (fn invocation => let
                  val (_,out) = HOLogic.dest_prod cell
                  val lookup_rules = (case strip_comb out of
                      (Const (name,_),[child]) => if name = @{const_name Comma_Guarded_Live}
                        then [lookup cid timed invocation receiver child] else error "foreign unary join action"
                    | (Const (name,_),[]) => if name = @{const_name Comma_Guarded_Invalid}
                        then [] else error "foreign nullary join action"
                    | (Const (name,_),[_,_]) => if name = @{const_name Comma_Guarded_Stop}
                        then [] else error "foreign binary join action"
                    | _ => error "nonliteral join action")
                  val singleton = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} [cell]
                  val request = join $ singleton $ receiver
                  fun target_live lookup_fact =
                    let
                      val source = Conv.rewr_conv (@{thm comma_sparse_join_live} RS @{thm eq_reflection})
                        (Thm.cterm_of ctxt request)
                      val selected = Conv.fun_conv (Conv.arg_conv (Conv.arg_conv
                        (Conv.rewr_conv lookup_fact))) (Thm.rhs_of source)
                      val masked = Conv.fun_conv (Conv.arg_conv (Simplifier.rewrite raw_context))
                        (Thm.rhs_of selected)
                      val empty = Conv.arg_conv (Conv.rewr_conv (@{thm comma_sparse_join_nil} RS @{thm eq_reflection}))
                        (Thm.rhs_of masked)
                      val append_eq = Comma_Sparse_Insert_Prefix.literal_append (Thm.rhs_of empty)
                    in Thm.transitive source (Thm.transitive selected (Thm.transitive masked
                      (Thm.transitive empty append_eq))) end
                  val fact = Comma_Proof_Profile.detail_scope session "sparse-cell-join" (SOME cid) invocation
                    "receiver-masked-join" (fn _ => timed "singleton" (fn () =>
                      case lookup_rules of [lookup_fact] => target_live lookup_fact
                      | [] => Simplifier.rewrite raw_context (Thm.cterm_of ctxt request)
                      | _ => error "unexpected receiver lookup count"))
                    |> exact "singleton join" request
                  val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact)))
                  val _ = if index mod 8 = 0 then Comma_Proof_Profile.report
                    ("raw cell join class=" ^ Int.toString cid ^ " completed=" ^ Int.toString index ^
                      " " ^ Comma_Proof_Profile.stage_profile_stats stages) else ()
                in fact end)
            fun assemble _ [] =
                  Conv.rewr_conv (@{thm comma_sparse_join_nil} RS @{thm eq_reflection})
                    (Thm.cterm_of ctxt (join $ HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} [] $ receiver))
              | assemble index (cell::rest) =
                  let
                    val suffix = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} rest
                    val source = Drule.infer_instantiate ctxt
                      [(("n",0),Thm.cterm_of ctxt (nat span)),(("cell",0),Thm.cterm_of ctxt cell),
                       (("rest",0),Thm.cterm_of ctxt suffix),(("receiver",0),Thm.cterm_of ctxt receiver)]
                      @{thm comma_guarded_decade_join_cons_single} |> mk_meta_eq
                    val first = one (index+1) cell
                    val tail = assemble (index+1) rest
                    val lifted = Thm.combination
                      (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt append)) first) tail
                    val normalized = Comma_Sparse_Insert_Prefix.literal_append (Thm.rhs_of lifted)
                  in timed "assembly" (fn () => Thm.transitive source (Thm.transitive lifted normalized)) end
            val raw = assemble 0 inputs
            val request = join $ left $ receiver
            val _ = exact "full raw join" request raw
            val raw_cells = HOLogic.dest_list (Thm.term_of (Thm.rhs_of raw))
            val _ = Output.physical_stderr ("raw cell join class=" ^ Int.toString cid ^
              " raw_cells=" ^ Int.toString (length raw_cells) ^ " lookup_hits=" ^ Int.toString (!lookup_hits - initial_hits) ^
              " lookup_misses=" ^ Int.toString (!lookup_misses - initial_misses) ^ " " ^
              Comma_Proof_Profile.stage_profile_stats stages ^ "\n")
            val compact = @{term comma_sparse_compact}
            val compact_eq = Comma_Proof_Profile.detail_scope session "sparse-cell-join" (SOME cid) parent
              "raw-row-compaction" (fn _ => timed "compact" (fn () =>
                #compact (Comma_Sparse_Insert_Prefix.make ctxt) (Thm.term_of (Thm.rhs_of raw))))
            val result = Thm.transitive
              (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt compact)) raw) compact_eq
            val _ = exact "compacted cell join" (compact $ request) result
            val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
            val final_packed = #packed_stats masks ()
            val _ = Comma_Proof_Profile.report ("raw cell join class=" ^ Int.toString cid ^
              " packed_hits=" ^ Int.toString (#hits final_packed - #hits initial_packed) ^
              " packed_misses=" ^ Int.toString (#misses final_packed - #misses initial_packed) ^
              " completed " ^ Comma_Proof_Profile.stage_profile_stats stages ^ " " ^
              Comma_Proof_Profile.stage_profile_stats (!packed_stages))
          in result end)
      fun issue cid span left receivers = issue_using cid span left receivers receivers
      fun issue_named cid span left definition =
        let
          val (named,def) = transfer definition
          val literal = Thm.term_of (Thm.rhs_of def)
          val _ = if fastype_of named = @{typ "comma_guarded_row list"} then ()
            else error "factored receiver vector has wrong type"
        in issue_using cid span left named literal end
      fun receiver_fact cid receiver child = lookup cid (fn _ => fn work => work ()) NONE receiver child
      fun rotation_fact shift bits = #theorem (#mask_rotate masks shift bits)
    in {issue=issue,issue_named=issue_named,receiver_fact=receiver_fact,rotation_fact=rotation_fact} end
  fun make_shared ctxt session = make_with_receipts ctxt session []
  fun make ctxt session cid =
    let val shared = make_shared ctxt session
    in {issue=fn span => fn left => fn receivers => #issue shared cid span left receivers} end
end
