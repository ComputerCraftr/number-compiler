(* Each insertion is computed by rewriting the actual HOL insert equation;
   support union is supplied by a kernel-certified numeric mask conversion. *)
structure Comma_Source_Frontier_Issuance =
struct
  fun make ctxt =
    let
      val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      fun goto item =
        (case strip_comb item of
          (Const (name,_),[program,shift,support]) =>
            if name = @{const_name Comma_Source_Goto} then SOME (program,shift,support)
            else NONE
        | _ => NONE)
      fun same (p,s,_) (q,t,_) = p aconv q andalso s aconv t
      fun closed term = not (Term.exists_subterm
        (fn Free _ => true | Var _ => true | Bound _ => true | _ => false) term)
      fun issue item items =
        let
          val current = HOLogic.dest_list items
          val _ = if closed item andalso closed items then ()
            else error "frontier insertion requires closed source fragments"
          val union = (case goto item of
              NONE => []
            | SOME entry =>
                (case get_first (fn other =>
                    (case goto other of
                      SOME candidate => if same entry candidate then SOME candidate else NONE
                    | NONE => NONE)) current of
                  NONE => []
                | SOME (_,_,other_support) =>
                    let val (_,_,support) = entry
                    in [#theorem (#mask_or masks support other_support)] end))
          val insert_context = arithmetic |> Simplifier.add_simps
            (@{thms comma_source_insert.simps comma_semantic_port_program.inject
              comma_semantic_port_program.distinct comma_phase_core_id.distinct} @ union)
          val request = @{term comma_source_insert} $ item $ items
          val conversion = Simplifier.rewrite insert_context (Thm.cterm_of ctxt request)
          val _ = if Thm.term_of (Thm.lhs_of conversion) aconv request andalso
              null (Thm.hyps_of conversion) andalso Thm.nprems_of conversion = 0
            then () else error "frontier insertion changed its exact request"
          val produced = Thm.term_of (Thm.rhs_of conversion)
          val _ = ignore (HOLogic.dest_list produced)
          val theorem = Drule.infer_instantiate ctxt
            [( ("item",0), Thm.cterm_of ctxt item),
             ( ("items",0), Thm.cterm_of ctxt items)]
            @{thm comma_source_insert_phase_equiv}
          val result = Conv.fconv_rule
            (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp conversion)) theorem
          val _ = if null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
              null (Thm.tpairs_of result) then () else error "frontier receipt is conditional"
        in {frontier=produced, conversion=conversion, theorem=result} end
      fun group items =
        let
          val values = HOLogic.dest_list items
          val item_type = @{typ comma_source_fragment}
          fun loop [] =
                let
                  val empty = HOLogic.mk_list item_type []
                  val eq = Simplifier.rewrite
                    (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms comma_source_group.simps})
                    (Thm.cterm_of ctxt (@{term comma_source_group} $ empty))
                in (empty,eq) end
            | loop (item :: rest) =
                let
                  val (tail,tail_eq) = loop rest
                  val {frontier,conversion,...} = issue item tail
                  val request = @{term comma_source_group} $ HOLogic.mk_list item_type (item :: rest)
                  val step = Drule.infer_instantiate ctxt
                    [(("item",0),Thm.cterm_of ctxt item),
                     (("items",0),Thm.cterm_of ctxt (HOLogic.mk_list item_type rest))]
                    @{thm comma_source_group.simps(2)} RS @{thm eq_reflection}
                  val insert_head = @{term comma_source_insert}
                  val tail_rewrite = Thm.combination
                    (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt insert_head))
                      (Thm.reflexive (Thm.cterm_of ctxt item))) tail_eq
                  val eq = Thm.transitive step (Thm.transitive tail_rewrite conversion)
                  val _ = if Thm.term_of (Thm.lhs_of eq) aconv request andalso
                      Thm.term_of (Thm.rhs_of eq) aconv frontier then ()
                    else error "grouping fold did not reduce to the certified frontier"
                in (frontier,eq) end
          val (frontier,eq) = loop values
          val rule = Drule.infer_instantiate ctxt
            [(("items",0),Thm.cterm_of ctxt items)] @{thm comma_source_group_phase_equiv}
          val theorem = Conv.fconv_rule
            (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp eq)) rule
          val _ = if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
              null (Thm.tpairs_of theorem) then () else error "grouped frontier receipt is conditional"
        in {frontier=frontier, theorem=theorem} end
    in {issue=issue, group=group} end
end
