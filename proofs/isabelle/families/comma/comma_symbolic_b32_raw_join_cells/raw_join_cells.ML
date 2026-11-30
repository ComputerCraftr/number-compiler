(* Each singleton join and zero-filtered receiver row is checked by the
   kernel. The cache key is the complete literal receiver lookup request. *)
structure Comma_B32_Raw_Join_Cells =
struct
  fun make ctxt session cid =
    let
      val natT = @{typ nat}
      val rowT = @{typ comma_guarded_row}
      fun nat n = HOLogic.mk_number natT n
      fun number t = (case try HOLogic.dest_number t of SOME (typ,n) =>
        if typ = natT andalso n >= 0 then SOME n else NONE | NONE => NONE)
      val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val and_head = Term.head_of @{term "a AND b :: nat"}
      val rotate_head = @{term comma_rotate_phase}
      val packed = Simplifier.make_simproc ctxt
        {name="comma_raw_join_packed",kind=Simplifier.Simproc,
         lhss=map (Term.map_aterms (fn Free (name,typ) => Var ((name,0),typ) | atom => atom))
           [@{term "a AND b :: nat"},@{term "comma_rotate_phase a b"}],
         proc=fn _ => fn _ => fn ct =>
           (case strip_comb (Thm.term_of ct) of
             (head,[a,b]) => (case (number a,number b) of
               (SOME shift,SOME _) => if head = and_head then SOME (#theorem (#mask_and masks a b))
                 else if head = rotate_head then SOME (#theorem (#mask_rotate masks shift b)) else NONE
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
      val stages = Comma_Proof_Profile.make_stage_totals "raw_join_cells"
        ["lookup", "singleton", "assembly", "compact"]
      fun timed stage work = Comma_Proof_Profile.time_stage stages stage work
      fun exact label request theorem =
        if Thm.term_of (Thm.lhs_of theorem) aconv request andalso
          null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
          null (Thm.tpairs_of theorem) then theorem else error (label ^ " changed exact request")
      fun lookup receiver child =
        let val request = receiver $ child
        in case Termtab.lookup (!lookups) request of
          SOME fact => (lookup_hits := !lookup_hits + 1; exact "receiver lookup" request fact)
        | NONE => let
            val fact = timed "lookup" (fn () =>
              Simplifier.rewrite lookup_context (Thm.cterm_of ctxt request)) |> exact "receiver lookup" request
            val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact)))
            val _ = lookups := Termtab.update (request,fact) (!lookups)
            val _ = lookup_misses := !lookup_misses + 1
          in fact end end
      fun issue span left receivers =
        Comma_Proof_Profile.semantic_scope session "sparse-cell-join" (SOME cid) NONE
          "raw-cell-join" (fn parent => let
            val inputs = HOLogic.dest_list left
            val _ = if length (HOLogic.dest_list receivers) = 46 then () else error "raw join needs 46 receivers"
            val _ = Output.physical_stderr ("raw cell join class=" ^ Int.toString cid ^
              " input_cells=" ^ Int.toString (length inputs) ^ "\n")
            val receiver = @{term comma_sparse_receive} $ receivers
            val join = @{term comma_guarded_decade_join} $ nat span
            val append = Term.head_of @{term "(xs::comma_guarded_row) @ ys"}
            fun one index cell =
              Comma_Proof_Profile.detail_scope session "sparse-cell-join" (SOME cid) parent
                "singleton-receiver" (fn _ => let
                  val (_,out) = HOLogic.dest_prod cell
                  val lookup_rules = (case strip_comb out of
                      (Const (name,_),[child]) => if name = @{const_name Comma_Guarded_Live}
                        then [lookup receiver child] else error "foreign unary join action"
                    | (Const (name,_),[]) => if name = @{const_name Comma_Guarded_Invalid}
                        then [] else error "foreign nullary join action"
                    | (Const (name,_),[_,_]) => if name = @{const_name Comma_Guarded_Stop}
                        then [] else error "foreign binary join action"
                    | _ => error "nonliteral join action")
                  val singleton = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} [cell]
                  val request = join $ singleton $ receiver
                  val fact = timed "singleton" (fn () => Simplifier.rewrite
                    (raw_context |> Simplifier.add_simps lookup_rules) (Thm.cterm_of ctxt request))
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
              " raw_cells=" ^ Int.toString (length raw_cells) ^ " lookup_hits=" ^ Int.toString (!lookup_hits) ^
              " lookup_misses=" ^ Int.toString (!lookup_misses) ^ " " ^
              Comma_Proof_Profile.stage_profile_stats stages ^ "\n")
            val compact = @{term comma_sparse_compact}
            val compact_eq = Comma_Proof_Profile.detail_scope session "sparse-cell-join" (SOME cid) parent
              "raw-row-compaction" (fn _ => timed "compact" (fn () =>
                #compact (Comma_Sparse_Insert_Prefix.make ctxt) (Thm.term_of (Thm.rhs_of raw))))
            val result = Thm.transitive
              (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt compact)) raw) compact_eq
            val _ = exact "compacted cell join" (compact $ request) result
            val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
            val _ = Output.physical_stderr ("raw cell join class=" ^ Int.toString cid ^
              " completed " ^ Comma_Proof_Profile.stage_profile_stats stages ^ "\n")
          in result end)
    in {issue=issue} end
end
