(* Bounded issuer against the single checked Level0 vector. Every receipt is
   checked against the same exact request accepted by row checkpoint assembly. *)
structure Comma_B32_Level1_Issuer =
struct
  fun closed label fact =
    if null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact)
    then () else error (label ^ " is conditional")
  fun definition_meta fact = (case Thm.prop_of fact of
    Const (@{const_name Pure.eq},_) $ _ $ _ => fact | _ => mk_meta_eq fact)
  fun make ctxt session seed previous raw_definition =
    let
      val _ = closed "Level1 seed" seed
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of seed))
      val seeds = (case args of [relation,rows,actual] =>
          if head aconv @{term "list_all2 :: (comma_guarded_row \<Rightarrow> comma_guarded_row \<Rightarrow> bool)
              \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list \<Rightarrow> bool"} andalso
            relation aconv @{term comma_guarded_phase_equiv} andalso actual aconv @{term "comma_guarded_bad_levels 0"}
          then rows else error "foreign Level1 source vector"
        | _ => error "foreign Level1 source vector shape")
      val _ = closed "Level0" previous
      val nat = HOLogic.mk_number @{typ nat}
      val _ = if Thm.term_of (Thm.lhs_of previous) aconv (@{term comma_sparse_levels} $ nat 0 $ seeds)
        then () else error "foreign Level0 equation"
      val literal = Thm.term_of (Thm.rhs_of previous)
      val rows = HOLogic.dest_list literal
      val _ = if length rows = 46 then () else error "Level0 width is not 46"
      val definition = definition_meta raw_definition
      val _ = closed "receiver definition" definition
      val _ = if Thm.term_of (Thm.rhs_of definition) aconv literal then ()
        else error "receiver definition is not the checked Level0 vector"
      val vector = Thm.term_of (Thm.lhs_of definition)
      val receiver = @{term comma_sparse_receive} $ vector
      val literal_receiver = @{term comma_sparse_receive} $ literal
      fun exact label request fact =
        (closed label fact;
         if Thm.term_of (Thm.lhs_of fact) aconv request then fact
         else error (label ^ " changed exact request"))
      fun lookups prior =
        let
          val table = fold (fn fact => fn acc =>
            let val fact' = Thm.transfer (Proof_Context.theory_of ctxt) fact
                val _ = closed "prior lookup" fact'
                val lhs = Thm.term_of (Thm.lhs_of fact')
            in case Termtab.lookup acc lhs of
                NONE => Termtab.update (lhs,fact') acc
              | SOME old => if Thm.prop_of old aconv Thm.prop_of fact' then acc
                  else error "conflicting prior lookup"
            end) prior Termtab.empty
          val owner = Comma_B32_Raw_Join_Cells.make_shared ctxt session
          fun issue child =
            let val request = receiver $ child
            in case Termtab.lookup table request of
                SOME fact => exact "prior lookup" request fact
              | NONE => Comma_Receiver_Factor.lookup ctxt definition child
                  (#receiver_fact owner 0 literal_receiver child) |> exact "new lookup" request
            end
        in map (issue o nat o IntInf.fromInt) (0 upto 45) end
      fun row receipts cid =
        let
          val _ = if cid >= 0 andalso cid < 46 then () else error "invalid Level1 row id"
          val left = nth rows cid
          val owner = Comma_B32_Raw_Join_Cells.make_with_receipts ctxt session receipts
          val named = #issue_named owner cid 1 left definition
          val result = Comma_Receiver_Factor.to_literal ctxt definition (nat 1) left named
          val expected = @{term comma_sparse_compact} $
            (@{term comma_guarded_decade_join} $ nat 1 $ left $ literal_receiver)
          val _ = exact "Level1 row" expected result
          val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
        in result RS @{thm meta_eq_to_obj_eq} end
      fun assemble receipts =
        #assemble (Comma_Sparse_Row_Checkpoint.make ctxt session false) seeds 0 previous receipts
    in {lookups=lookups,row=row,assemble=assemble,seeds=seeds,previous=previous} end
  fun rotation_shard ctxt session lookups prior shard total =
    let
      val _ = if total > 0 andalso shard >= 0 andalso shard < total then ()
        else error "invalid rotation shard"
      fun guards fact =
        (closed "receiver lookup" fact;
         map (fst o HOLogic.dest_prod) (HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact))))
      val words = Termtab.dest (fold (fn t => Termtab.update (t,()))
        (maps guards lookups) Termtab.empty) |> map fst
      val from = length words * shard div total
      val until = length words * (shard + 1) div total
      val selected = take (until - from) (drop from words)
      val table = fold (fn fact => fn acc =>
        let val fact' = Thm.transfer (Proof_Context.theory_of ctxt) fact
            val _ = closed "prior rotation" fact'
            val lhs = Thm.term_of (Thm.lhs_of fact')
        in case Termtab.lookup acc lhs of NONE => Termtab.update (lhs,fact') acc
          | SOME old => if Thm.prop_of old aconv Thm.prop_of fact' then acc
            else error "conflicting rotation equation" end) prior Termtab.empty
      val owner = Comma_B32_Raw_Join_Cells.make_shared ctxt session
      val shift = HOLogic.mk_number @{typ nat} 1
      fun issue word =
        let val request = @{term comma_rotate_phase} $ shift $ word
            val fact = case Termtab.lookup table request of SOME old => old
              | NONE => #rotation_fact owner 1 word
            val _ = closed "rotation receipt" fact
        in if Thm.term_of (Thm.lhs_of fact) aconv request then fact
          else error "rotation request mismatch" end
      val _ = Comma_Proof_Profile.report ("all receiver rotations shard=" ^ Int.toString shard ^
        " words=" ^ Int.toString (length selected) ^ " total=" ^ Int.toString (length words))
    in map issue selected end

end
