(* Exact componentwise parent issuer. Every vector and packed operation is a
   kernel equation; no proposed row is admitted as a semantic certificate. *)
structure Comma_MDD_Vector_Parent =
struct
  fun issue_profiled ctxt session root parent {period,children,labels,child_rows} =
    let
      fun run scope =
    let
      fun detail stage work = if session = "" then work () else
        Comma_Proof_Profile.detail_scope session "future" root scope stage (fn _ => work ())
      val natT = @{typ nat}
      val rowT = HOLogic.mk_prodT (natT,natT)
      val childT = HOLogic.mk_prodT (natT,HOLogic.listT rowT)
      fun nat n = HOLogic.mk_number natT n
      fun row_term rows = HOLogic.mk_list rowT
        (map (fn (cid,bits) => HOLogic.mk_prod (nat cid,bits)) rows)
      val labels_term = HOLogic.mk_list natT (map nat labels)
      val child_term = HOLogic.mk_list natT (map nat children)
      val table = HOLogic.mk_list childT
        (map (fn (id,rows) => HOLogic.mk_prod (nat id,row_term rows)) child_rows)
      val child_function = @{term comma_mdd_child_rows_lookup} $ table
      val slots = map_index (fn (i,id) => HOLogic.mk_prod (nat i,nat id)) children
      val slot_term = HOLogic.mk_list (HOLogic.mk_prodT (natT,natT)) slots
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val selection_context = arithmetic |> Simplifier.add_simps @{thms comma_mdd_child_rows_lookup.simps}
      val sorted = detail "vector-sorted-labels" (fn () =>
        Comma_MDD_Lookup_Alignment.sorted ctxt labels_term)
      fun child (id,rows) =
        let
          val row = row_term rows
          val selection = detail ("vector-child-" ^ Int.toString id ^ "-selection") (fn () =>
            Simplifier.rewrite selection_context (Thm.cterm_of ctxt (child_function $ nat id)))
          val _ = if Thm.term_of (Thm.rhs_of selection) aconv row then ()
            else error "Vector parent child selector changed its row"
          val vector = detail ("vector-child-" ^ Int.toString id ^ "-alignment") (fn () =>
            Comma_MDD_Lookup_Alignment.issue_sorted ctxt sorted row labels_term)
        in (id,(selection,vector)) end
      val vectors = map child child_rows
      val slots_prop = HOLogic.mk_Trueprop (HOLogic.mk_eq (slot_term,
        @{term "zip :: nat list \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list"} $
          (@{term "upt :: nat \<Rightarrow> nat \<Rightarrow> nat list"} $ nat 0 $
            (@{term "length :: nat list \<Rightarrow> nat"} $ child_term)) $ child_term))
      val slots_exact = Goal.prove ctxt [] [] slots_prop (fn _ =>
        simp_tac (arithmetic |> Simplifier.add_simps @{thms list.size upt_rec zip.simps list.case}) 1)
      val rule = Drule.infer_instantiate ctxt
        [(("period",0),Thm.cterm_of ctxt (nat period)),(("children",0),Thm.cterm_of ctxt child_term),
         (("labels",0),Thm.cterm_of ctxt labels_term),(("child_rows",0),Thm.cterm_of ctxt child_function),
         (("slots",0),Thm.cterm_of ctxt slot_term)] @{thm comma_mdd_sparse_parent_slot_vectors}
      val parent = (rule OF [slots_exact]) RS @{thm eq_reflection}
      val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val and_head = Term.head_of @{term "a AND b :: nat"}
      val or_head = Term.head_of @{term "a OR b :: nat"}
      fun literal t = can HOLogic.dest_number t
      fun pattern t = Term.map_aterms
        (fn Free (name,typ) => Var ((name,0),typ) | atom => atom) t
      val packed = Simplifier.make_simproc ctxt
        {name="comma_mdd_vector_packed",kind=Simplifier.Simproc,
         lhss=map pattern [@{term "a AND b :: nat"},@{term "a OR b :: nat"}],
         proc=fn _ => fn _ => fn ct =>
           (case strip_comb (Thm.term_of ct) of (head,[a,b]) =>
             if literal a andalso literal b then
               if head = and_head then SOME (#theorem (#mask_and guards a b))
               else if head = or_head then SOME (#theorem (#mask_or guards a b)) else NONE
             else NONE | _ => NONE),identifier=[]}
      val evaluate = arithmetic |> Simplifier.add_proc packed |> Simplifier.add_simps
        @{thms list.map list.size list.case zip.simps zip_Cons_Cons prod.case replicate.simps}
      val zero_spine = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
        @{thms list.map}
      fun cons_parts rhs =
        let
          val (with_head,tail) = Thm.dest_comb rhs
          val (cons,head) = Thm.dest_comb with_head
          val _ = (case Thm.term_of cons of Const (name,_) =>
              if name = @{const_name Cons} then () else error "Vector conversion expected Cons"
            | _ => error "Vector conversion expected Cons")
        in (cons,head,tail) end
      fun zip_literal input =
        let
          val (with_left,right) = Thm.dest_comb input
          val (_,left) = Thm.dest_comb with_left
          val left_size = length (HOLogic.dest_list (Thm.term_of left))
          val right_size = length (HOLogic.dest_list (Thm.term_of right))
          val _ = if left_size = right_size then () else error "Vector zip length mismatch"
          fun loop 0 ct = Conv.rewr_conv (@{thm zip_Nil} RS @{thm eq_reflection}) ct
            | loop n ct =
                let
                  val step = Conv.rewr_conv (@{thm zip_Cons_Cons} RS @{thm eq_reflection}) ct
                  val (cons,head,tail) = cons_parts (Thm.rhs_of step)
                  val rest = loop (n-1) tail
                  val result = Thm.combination
                    (Thm.combination (Thm.reflexive cons) (Thm.reflexive head)) rest
                in Thm.transitive step result end
        in loop left_size input end
      fun or_literal input =
        let
          val (_,zip_ct) = Thm.dest_comb input
          val (zip_left,right) = Thm.dest_comb zip_ct
          val (_,left) = Thm.dest_comb zip_left
          val left_size = length (HOLogic.dest_list (Thm.term_of left))
          val right_size = length (HOLogic.dest_list (Thm.term_of right))
          val _ = if left_size = right_size then () else error "Vector OR length mismatch"
          fun loop 0 ct = Conv.rewr_conv (@{thm comma_mdd_vector_or_nil} RS @{thm eq_reflection}) ct
            | loop n ct =
                let
                  val step = Conv.rewr_conv (@{thm comma_mdd_vector_or_cons} RS @{thm eq_reflection}) ct
                  val (cons,head,tail) = cons_parts (Thm.rhs_of step)
                  val (operator,args) = strip_comb (Thm.term_of head)
                  val (a,b) = (case args of [a,b] => (a,b) | _ => error "Vector OR head shape")
                  val _ = if operator = or_head andalso literal a andalso literal b then ()
                    else error "Vector OR head is not a closed literal operation"
                  val head_eq = #theorem (#mask_or guards a b)
                  val _ = if Thm.term_of (Thm.lhs_of head_eq) aconv Thm.term_of head then ()
                    else error "Vector OR certificate changed its exact head"
                  val rest = loop (n-1) tail
                  val result = Thm.combination (Thm.combination (Thm.reflexive cons) head_eq) rest
                in Thm.transitive step result end
        in loop left_size input end
      fun operands slot id = detail ("vector-slot-" ^ Int.toString slot ^ "-and") (fn () =>
        let
          val (selection,vector) = (case AList.lookup (op =) vectors id of
            SOME pair => pair | NONE => error "Vector parent child missing")
          val guard = @{term comma_phase_class} $ nat period $ nat 0 $ nat slot
          val lookup = @{term comma_mdd_sparse_mask_lookup} $ (child_function $ nat id)
          val f = Abs ("cid",natT, and_head $ guard $ (lookup $ Bound 0))
          val request = @{term "map :: (nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat list"} $ f $ labels_term
          val factored = Conv.rewr_conv (@{thm comma_mdd_guarded_lookup_vector} RS @{thm eq_reflection})
            (Thm.cterm_of ctxt request)
          val replaced = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
            Simplifier.add_simps [selection,vector,#guard guards period 0 slot]) (Thm.rhs_of factored)
          val result = Simplifier.rewrite evaluate (Thm.rhs_of replaced)
        in Thm.transitive factored (Thm.transitive replaced result) end)
      fun fold [] input =
            let
              val step = Conv.rewr_conv (@{thm comma_mdd_vector_fold_nil} RS @{thm eq_reflection}) input
              val as_map = Conv.rewr_conv
                (Thm.symmetric (@{thm map_replicate_const} RS @{thm eq_reflection})) (Thm.rhs_of step)
              val expanded = Simplifier.rewrite zero_spine (Thm.rhs_of as_map)
              val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of expanded)))
            in Thm.transitive step (Thm.transitive as_map expanded) end
        | fold ((slot,id)::rest) input =
            let
              val (fold_two,initial) = Thm.dest_comb input
              val (fold_one,slot_ct) = Thm.dest_comb fold_two
              val (_,slot_tail) = Thm.dest_comb slot_ct
              val tail_input = Thm.apply (Thm.apply fold_one slot_tail) initial
              val raw_step = Conv.rewr_conv (@{thm comma_mdd_vector_fold_cons} RS @{thm eq_reflection}) input
              val pair_step = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
                Simplifier.add_simp @{thm prod.case}) (Thm.rhs_of raw_step)
              val step = Thm.transitive raw_step pair_step
              val operand = operands slot id
              val tail = fold rest tail_input
              val substituted = detail ("vector-slot-" ^ Int.toString slot ^ "-substitution") (fn () =>
                let
                  val (map_head,zip_input) = Thm.dest_comb (Thm.rhs_of step)
                  val (zip_left,tail_input') = Thm.dest_comb zip_input
                  val (zip_head,operand_input) = Thm.dest_comb zip_left
                  val operand_match = Thm.term_of operand_input aconv Thm.term_of (Thm.lhs_of operand)
                  val tail_match = Thm.term_of tail_input' aconv Thm.term_of (Thm.lhs_of tail)
                in
                  if operand_match andalso tail_match then
                    let val zipped = Thm.combination (Thm.combination (Thm.reflexive zip_head) operand) tail
                    in Thm.combination (Thm.reflexive map_head) zipped end
                  else
                    let
                      val _ = Comma_Proof_Profile.report ("Vector slot " ^ Int.toString slot ^
                        " positioned substitution fallback operand=" ^ Bool.toString operand_match ^
                        " tail=" ^ Bool.toString tail_match)
                    in Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
                      Simplifier.add_simps [operand,tail]) (Thm.rhs_of step) end
                end)
              val final = detail ("vector-slot-" ^ Int.toString slot ^ "-or") (fn () =>
                or_literal (Thm.rhs_of substituted))
            in Thm.transitive step (Thm.transitive substituted final) end
      val (zip_head,fold_input) = Thm.dest_comb (Thm.rhs_of parent)
      val folded = fold (map_index I children) fold_input
      val lifted = Thm.combination (Thm.reflexive zip_head) folded
      val zipped = detail "vector-zip-assembly" (fn () =>
        zip_literal (Thm.rhs_of lifted))
      val result = Thm.transitive parent (Thm.transitive lifted zipped)
      val expected = @{term comma_mdd_sparse_parent} $ nat period $ child_term $ labels_term $ child_function
      val _ = if Thm.term_of (Thm.lhs_of result) aconv expected andalso
          null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso null (Thm.tpairs_of result)
        then () else error "Vector parent changed its exact request"
      val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
    in result end
    in if session = "" then run parent else
      Comma_Proof_Profile.semantic_scope session "future" root parent "vector-parent-issuance" run end
  fun issue ctxt args = issue_profiled ctxt "" NONE NONE args
end
