(* A host search proposes the first matching literal label. A kernel proof
   checks all earlier label inequalities and the one exact bitwise union. *)
structure Comma_Sparse_Insert_Prefix =
struct
  fun make ctxt =
    let
      val rowT = @{typ comma_guarded_row}
      val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val times = Comma_Proof_Profile.make_stage_totals "sparse_prefix_compact"
        ["fold_unfold", "insertion", "assembly"]
      fun timed stage work = Comma_Proof_Profile.time_stage times stage work
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val labels = arithmetic |> Simplifier.add_simps
        @{thms list_all_Nil_iff list_all_Cons_iff prod.case comma_guarded_decade.inject comma_guarded_decade.distinct
          comma_decade_terminal.inject comma_decade_terminal.distinct}
      fun insert cell row =
        let
          val (bits,out) = HOLogic.dest_prod cell
          val _ = ignore (HOLogic.dest_number bits)
          fun split prefix [] = (rev prefix,NONE)
            | split prefix (item::rest) =
                let val (_,result) = HOLogic.dest_prod item
                in if result aconv out then (rev prefix,SOME (item,rest))
                  else split (item::prefix) rest end
          val (prefix,found) = split [] (HOLogic.dest_list row)
          val prefix_term = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} prefix
          val predicate = @{term "(\<lambda>prefix out. list_all (\<lambda>(_,result). result \<noteq> out) prefix) :: comma_guarded_row \<Rightarrow> comma_guarded_decade \<Rightarrow> bool"}
          val clean = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (predicate $ prefix_term $ out))
            (fn _ => simp_tac labels 1)
          val instances = [(("prefix",0),Thm.cterm_of ctxt prefix_term),
            (("out",0),Thm.cterm_of ctxt out),(("bits",0),Thm.cterm_of ctxt bits)]
          val (raw,additional) = (case found of
              NONE => (Drule.infer_instantiate ctxt instances @{thm comma_sparse_insert_absent_prefix} OF [clean],[])
            | SOME (matched,rest) =>
                let
                  val (guard,_) = HOLogic.dest_prod matched
                  val suffix = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} rest
                  val theorem = Drule.infer_instantiate ctxt
                    (instances @ [(("guard",0),Thm.cterm_of ctxt guard),
                      (("suffix",0),Thm.cterm_of ctxt suffix)]) @{thm comma_sparse_insert_first_match} OF [clean]
                  val union = #theorem (#mask_or masks bits guard)
                in (theorem,[union]) end)
          val eq = raw RS @{thm eq_reflection}
          val simplify = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps (@{thms append.simps} @ additional)
          val lhs = Simplifier.rewrite
            (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms append.simps})
            (Thm.lhs_of eq)
          val rhs = Simplifier.rewrite simplify (Thm.rhs_of eq)
          val result = Thm.transitive (Thm.symmetric lhs) (Thm.transitive eq rhs)
          val request = @{term comma_sparse_insert} $ cell $ row
          val _ = if Thm.term_of (Thm.lhs_of result) aconv request andalso
            null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
            null (Thm.tpairs_of result) then () else error "prefix insertion lost request"
          val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
        in result end
      fun compact row =
        let
          val cells = HOLogic.dest_list row
          val cellT = @{typ "nat \<times> comma_guarded_decade"}
          val empty = HOLogic.mk_list cellT []
          val fold = @{term "foldr comma_sparse_insert"}
          val insert_head = @{term comma_sparse_insert}
          fun loop [] = timed "fold_unfold" (fn () =>
                Conv.rewr_conv (@{thm comma_sparse_foldr_applied_nil} RS @{thm eq_reflection})
                  (Thm.cterm_of ctxt (fold $ empty $ empty)))
            | loop (cell::rest) =
                let
                  val suffix = HOLogic.mk_list cellT (cell::rest)
                  val step = timed "fold_unfold" (fn () =>
                    Conv.rewr_conv (@{thm comma_sparse_foldr_applied_cons} RS @{thm eq_reflection})
                      (Thm.cterm_of ctxt (fold $ suffix $ empty)))
                  val tail = loop rest
                  val previous = Thm.term_of (Thm.rhs_of tail)
                  val lifted = Thm.combination
                    (Thm.reflexive (Thm.cterm_of ctxt (insert_head $ cell))) tail
                  val chosen = timed "insertion" (fn () => insert cell previous)
                in timed "assembly" (fn () => Thm.transitive step (Thm.transitive lifted chosen)) end
          val definition = Conv.rewr_conv (mk_meta_eq @{thm comma_sparse_compact_def})
            (Thm.cterm_of ctxt (@{term comma_sparse_compact} $ row))
          val result = Thm.transitive definition (loop cells)
          val _ = if Thm.term_of (Thm.lhs_of result) aconv (@{term comma_sparse_compact} $ row) andalso
            null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
            null (Thm.tpairs_of result) then () else error "prefix compact changed exact request"
          val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
        in result end
    in {insert=insert,compact=compact,stats=fn () => Comma_Proof_Profile.stage_profile_stats times} end
end
