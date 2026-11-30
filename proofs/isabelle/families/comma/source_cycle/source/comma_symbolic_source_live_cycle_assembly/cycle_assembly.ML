(* Assemble only individually checked adjacency theorems, in proposal order. *)
structure Comma_Source_Live_Cycle_Assembly =
struct
  fun publish facts lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val definition = mk_meta_eq @{thm comma_source_live_cycle_candidate_def}
      val rows_term = Thm.term_of (Thm.rhs_of definition)
      val rows = HOLogic.dest_list rows_term
      val _ = if length rows = 314 andalso length facts = 314 then ()
        else error "source cycle needs exactly 314 ordered edge receipts"
      val following = tl rows @ [hd rows]
      fun check ((row,next),fact) =
        let val expected = HOLogic.mk_Trueprop (@{term comma_point_cycle_step} $ row $ next)
        in if Thm.prop_of fact aconv expected andalso null (Thm.hyps_of fact) andalso
            Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then ()
          else error "source cycle edge is missing, conditional, or out of order" end
      val pairs = rows ~~ following
      val _ = List.app check (pairs ~~ facts)
      val pair_terms = map HOLogic.mk_prod pairs
      val pairT = fastype_of (hd pair_terms)
      val empty_pairs = HOLogic.mk_list pairT []
      val cons = Const (@{const_name Cons},pairT --> HOLogic.listT pairT --> HOLogic.listT pairT)
      val empty = @{thm comma_point_cycle_pairs_nil}
      fun prepend ((row,next),fact) (tail,proof) =
        let
          val rule = Drule.infer_instantiate ctxt
            [( ("row",0),Thm.cterm_of ctxt row),(("following",0),Thm.cterm_of ctxt next),
             (("rest",0),Thm.cterm_of ctxt tail)] @{thm comma_point_cycle_pairs_cons}
          val result = rule OF [fact,proof]
        in (cons $ HOLogic.mk_prod (row,next) $ tail,result) end
      val (literal_pairs,chain) = fold_rev prepend (pairs ~~ facts) (empty_pairs,empty)
      val pair_list = HOLogic.mk_list pairT pair_terms
      val _ = if literal_pairs aconv pair_list then () else error "source cycle pair ordering changed"
      val zip = Const (@{const_name zip},fastype_of rows_term --> fastype_of rows_term --> fastype_of pair_list)
      val tl_op = Const (@{const_name tl},fastype_of rows_term --> fastype_of rows_term)
      val hd_op = Const (@{const_name hd},fastype_of rows_term --> fastype_of (hd rows))
      val append = Const (@{const_name append},fastype_of rows_term --> fastype_of rows_term --> fastype_of rows_term)
      val list_tail = append $ (tl_op $ rows_term) $ HOLogic.mk_list (fastype_of (hd rows)) [hd_op $ rows_term]
      val pairs_prop = HOLogic.mk_Trueprop (HOLogic.mk_eq (pair_list,zip $ rows_term $ list_tail))
      val list_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
        @{thms zip_Cons_Cons zip_Nil list.sel append.simps}
      val pair_eq = Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Source_Live_Cycle_Assembly"
        "source-cycle" NONE NONE "ordered-pair-zip"
        (fn _ => Goal.prove ctxt [] [] pairs_prop (fn _ => simp_tac list_context 1))
      val nonempty = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop
        (HOLogic.mk_not (HOLogic.mk_eq (rows_term,HOLogic.mk_list (fastype_of (hd rows)) []))))
        (fn {context,...} => simp_tac context 1)
      val raw = @{thm comma_point_cycle_obligations_from_pairs} OF [nonempty,pair_eq,chain]
      val lifted = Thm.combination
        (Thm.reflexive (Thm.cterm_of ctxt (Term.head_of @{prop True})))
        (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt @{term comma_point_cycle_trace_obligations})) definition)
      val result = Thm.equal_elim (Thm.symmetric lifted) raw
      val expected = HOLogic.mk_Trueprop (@{term comma_point_cycle_trace_obligations} $
        @{term comma_source_live_cycle_candidate})
      val _ = if Thm.prop_of result aconv expected andalso null (Thm.hyps_of result) andalso
          Thm.nprems_of result = 0 andalso null (Thm.tpairs_of result) then ()
        else error "source cycle assembly changed exact proposition"
      val (_,next) = Local_Theory.note ((Binding.name "comma_source_live_cycle_checked",[]),[result]) lthy
    in next end
end
