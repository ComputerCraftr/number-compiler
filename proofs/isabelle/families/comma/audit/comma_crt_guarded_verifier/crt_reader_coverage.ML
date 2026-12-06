(* Certify presence on the complete admitted clock product, once per
   reachable typed reader. This proof does not inspect the payload. *)
structure Comma_CRT_Reader_Coverage =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor

  fun make ctxt graph limit =
    let
      val clock = Free ("crt_clock",clockT)
      val whole = map (fn width => IntInf.toInt (IntInf.<< (1,Word.fromInt width)) - 1) domains
      val masks = Cofactor.guard whole
      val premise = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock,@{term comma_crt_box} $ masks))
      val facts = Unsynchronized.ref Inttab.empty
      val issued = Unsynchronized.ref 0
      fun proposition ({kind,read,...}: node) =
        let
          val optionT = Term.range_type (read_type kind)
          val empty = Const (@{const_name None},optionT)
        in
          HOLogic.mk_Trueprop (HOLogic.mk_not
            (HOLogic.mk_eq (Thm.term_of read $ clock,empty)))
        end
      fun check id =
        (case Inttab.lookup (!facts) id of
          SOME proof => proof
        | NONE =>
            let
              val _ = if !issued < limit then issued := !issued + 1
                else error "CRT reader coverage exceeds its node budget"
              val node = get graph id
              val proof = issue node
              val _ = facts := Inttab.update_new (id,proof) (!facts)
            in proof end)
      and issue node =
        (case #shape (node: node) of
          Literal _ =>
            Goal.prove ctxt ["crt_clock"] [premise] (proposition node)
              (fn {context,...} => SOLVED' (simp_tac context) 1)
        | Decision (axis,links) =>
            let
              val (_,edges) = Term.dest_comb (Thm.term_of (body node))
              val children = map (check o snd) links
              val rule = Drule.infer_instantiate ctxt
                (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t))
                  [("c",clock),("masks",masks),("axis",nat axis),("edges",edges)])
                @{thm comma_crt_choose_covered}
            in
              Goal.prove ctxt ["crt_clock"] [premise] (proposition node)
                (fn {context,prems} =>
                  let
                    val scalar = context |> Simplifier.add_simps
                      @{thms list.set nth_Cons' fst_conv}
                    val clauses = put_simpset HOL_basic_ss context |> Simplifier.add_simps
                      @{thms list_all_Nil_iff list_all_Cons_iff snd_conv}
                    fun finish [] = resolve_tac context @{thms TrueI} 1
                      | finish (child::rest) =
                          resolve_tac context @{thms conjI} 1 THEN
                          resolve_tac context [child OF prems] 1 THEN finish rest
                  in
                    Local_Defs.unfold0_tac context (map Lazy.force (the_list (#definition node))) THEN
                    resolve_tac context [rule] 1 THEN resolve_tac context prems 1 THEN
                    SOLVED' (simp_tac scalar) 1 THEN
                    SOLVED' (SELECT_GOAL (auto_tac scalar)) 1 THEN
                    simp_tac clauses 1 THEN finish children
                  end)
            end)
      fun covered id =
        let
          val checked = check id
          val admitted = HOLogic.mk_Trueprop (@{term comma_summary_clock_admitted} $ clock)
        in
          Goal.prove ctxt ["crt_clock"] [admitted] (proposition (get graph id))
            (fn {context,prems} =>
              resolve_tac context [checked] 1 THEN
              resolve_tac context @{thms comma_crt_full_box_admitted[THEN iffD2]} 1 THEN
              resolve_tac context prems 1)
        end
    in covered end
end
