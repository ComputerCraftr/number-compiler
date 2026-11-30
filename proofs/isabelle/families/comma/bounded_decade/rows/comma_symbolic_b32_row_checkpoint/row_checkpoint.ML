(* Optional downstream checkpoint path. Existing row-square implementations
   and checked source heaps are unchanged. *)
structure Comma_Sparse_Row_Checkpoint =
struct
  fun make ctxt session allow_stops =
    let
      val engine = if allow_stops then Comma_Sparse_Levels.make_full ctxt session
        else Comma_Sparse_Levels.make ctxt session
      val nat = HOLogic.mk_number @{typ nat}
      val levels = @{term comma_sparse_levels}
      fun predecessor seeds level previous =
        let
          val _ = if level >= 0 andalso level < 5 then () else error "invalid checkpoint level"
          val _ = if Thm.term_of (Thm.lhs_of previous) aconv (levels $ nat level $ seeds) andalso
            null (Thm.hyps_of previous) andalso Thm.nprems_of previous = 0 andalso
            null (Thm.tpairs_of previous) then () else error "checkpoint has foreign predecessor"
          val value = Thm.term_of (Thm.rhs_of previous)
          val rows = HOLogic.dest_list value
          val _ = if length rows = 46 then () else error "checkpoint predecessor width changed"
        in (value,rows,IntInf.toInt (IntInf.pow (2,level))) end
      fun expected span value input = @{term comma_sparse_compact} $
        (@{term comma_guarded_decade_join} $ nat span $ input $ (@{term comma_sparse_receive} $ value))
      fun closed label theorem =
        if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
          null (Thm.tpairs_of theorem) then () else error (label ^ " is conditional")
      fun issue seeds level previous cid =
        let
          val (value,rows,span) = predecessor seeds level previous
          val _ = if cid >= 0 andalso cid < 46 then () else error "invalid checkpoint class"
          val input = nth rows cid
          val meta = Comma_Proof_Profile.semantic_scope session "sparse-row-checkpoint" (SOME cid) NONE
            "receiver-row" (fn _ => #compact_join engine span input value)
          val _ = if Thm.term_of (Thm.lhs_of meta) aconv expected span value input then ()
            else error "checkpoint changed exact row request"
          val _ = closed "row checkpoint" meta
          val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of meta)))
        in meta RS @{thm meta_eq_to_obj_eq} end
      fun assemble seeds level previous receipts =
        let
          val (value,rows,span) = predecessor seeds level previous
          val _ = if length receipts = 46 then () else error "checkpoint requires 46 row receipts"
          fun check (input,fact) =
            let
              val (lhs,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of fact))
              val _ = if lhs aconv expected span value input then () else error "checkpoint row has wrong class or source"
              val _ = closed "row receipt" fact
              val _ = ignore (HOLogic.dest_list rhs)
            in () end
          val _ = List.app check (rows ~~ receipts)
          val relation = @{term "\<lambda>left result. comma_sparse_compact
              (comma_guarded_decade_join n left (comma_sparse_receive rows)) = result"}
            |> Term.subst_free [(@{term "n::nat"},nat span),(@{term "rows::comma_guarded_row list"},value)]
          val cons_rule = @{lemma "R x y \<Longrightarrow> list_all2 R xs ys \<Longrightarrow>
            list_all2 R (x#xs) (y#ys)" by simp}
          val nil_rule = @{lemma "list_all2 R [] []" by simp}
          val cons = Drule.infer_instantiate ctxt [(("R",0),Thm.cterm_of ctxt relation)] cons_rule
          val empty = Drule.infer_instantiate ctxt [(("R",0),Thm.cterm_of ctxt relation)] nil_rule
          val chain = fold_rev (fn fact => fn tail => cons OF [fact,tail]) receipts empty
          val square = @{thm comma_sparse_square_from_row_receipts} OF [chain]
          val power_request = @{term "(2::nat)^k"} |> Term.subst_free [(@{term "k::nat"},nat level)]
          val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
          val powers = arithmetic |> Simplifier.add_simps @{thms power_numeral_even power_numeral_odd power_one_right power_0}
          val power = Simplifier.rewrite powers (Thm.cterm_of ctxt power_request)
          val _ = if Thm.term_of (Thm.rhs_of power) aconv nat span then () else error "checkpoint span changed"
          val step = Drule.infer_instantiate ctxt
            [(("k",0),Thm.cterm_of ctxt (nat level))] @{thm comma_sparse_level_from_checked_square}
          val result = mk_meta_eq (step OF [previous RS @{thm meta_eq_to_obj_eq},
            power RS @{thm meta_eq_to_obj_eq},square])
          val index = Conv.fun_conv (Conv.arg_conv (Simplifier.rewrite arithmetic)) (Thm.lhs_of result)
          val exact = Thm.transitive (Thm.symmetric index) result
          val _ = if Thm.term_of (Thm.lhs_of exact) aconv (levels $ nat (level+1) $ seeds) andalso
            length (HOLogic.dest_list (Thm.term_of (Thm.rhs_of exact))) = 46 then ()
            else error "checkpoint successor changed exact level"
          val _ = closed "checkpoint successor" exact
        in exact end
    in {issue=issue,assemble=assemble} end
end
