(* Downstream reusable level compiler; original Level1 sessions stay intact. *)
structure Comma_B32_Level_Generic =
struct
  fun checked label fact =
    if null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact)
    then () else error (label ^ " is conditional")
  fun meta fact = (case Thm.prop_of fact of Const (@{const_name Pure.eq},_) $ _ $ _ => fact
    | _ => mk_meta_eq fact)
  fun make ctxt session seed previous raw_definition level =
    let
      val _ = if level >= 0 andalso level < 5 then () else error "invalid sparse level"
      val _ = checked "source seed" seed
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of seed))
      val seeds = (case args of [relation,rows,actual] =>
        if head aconv @{term "list_all2 :: (comma_guarded_row \<Rightarrow> comma_guarded_row \<Rightarrow> bool)
            \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list \<Rightarrow> bool"} andalso
          relation aconv @{term comma_guarded_phase_equiv} andalso actual aconv @{term "comma_guarded_bad_levels 0"}
        then rows else error "foreign sparse source vector" | _ => error "foreign sparse seed shape")
      val nat = HOLogic.mk_number @{typ nat}
      val span = IntInf.pow (2,level)
      val _ = checked "sparse predecessor" previous
      val _ = if Thm.term_of (Thm.lhs_of previous) aconv (@{term comma_sparse_levels} $ nat (IntInf.fromInt level) $ seeds)
        then () else error "foreign sparse predecessor"
      val literal = Thm.term_of (Thm.rhs_of previous)
      val rows = HOLogic.dest_list literal
      val _ = if length rows = 46 then () else error "sparse predecessor width is not 46"
      val definition = meta raw_definition
      val _ = checked "receiver definition" definition
      val _ = if Thm.term_of (Thm.rhs_of definition) aconv literal then ()
        else error "receiver definition does not name sparse predecessor"
      val vector = Thm.term_of (Thm.lhs_of definition)
      val receiver = @{term comma_sparse_receive} $ vector
      val literal_receiver = @{term comma_sparse_receive} $ literal
      fun lookups () =
        let val owner = Comma_B32_Raw_Join_Cells.make_shared ctxt session
            fun issue cid =
              let val child = nat (IntInf.fromInt cid)
                  val fact = Comma_Receiver_Factor.lookup ctxt definition child
                    (#receiver_fact owner cid literal_receiver child)
              in if Thm.term_of (Thm.lhs_of fact) aconv (receiver $ child) then fact
                else error "factored lookup request mismatch" end
        in map issue (0 upto 45) end
      fun row receipts cid =
        let
          val _ = if cid >= 0 andalso cid < 46 then () else error "invalid sparse row id"
          val left = nth rows cid
          val owner = Comma_B32_Raw_Join_Cells.make_with_receipts ctxt session receipts
          val named = #issue_named owner cid span left definition
          val result = Comma_Receiver_Factor.to_literal ctxt definition (nat span) left named
          val expected = @{term comma_sparse_compact} $
            (@{term comma_guarded_decade_join} $ nat span $ left $ literal_receiver)
          val _ = checked "sparse row" result
          val _ = if Thm.term_of (Thm.lhs_of result) aconv expected then ()
            else error "sparse row request mismatch"
          val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
        in result RS @{thm meta_eq_to_obj_eq} end
      fun assemble receipts =
        #assemble (Comma_Sparse_Row_Checkpoint.make ctxt session false) seeds level previous receipts
    in {lookups=lookups,row=row,assemble=assemble} end
  fun rotations ctxt session lookups shift shard total =
    let
      val _ = if shift >= 0 andalso total > 0 andalso shard >= 0 andalso shard < total then ()
        else error "invalid sparse rotation shard"
      fun guards fact = (checked "receiver lookup" fact;
        map (fst o HOLogic.dest_prod) (HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact))))
      val words = Termtab.dest (fold (fn t => Termtab.update (t,())) (maps guards lookups) Termtab.empty) |> map fst
      val first = length words * shard div total
      val last = length words * (shard + 1) div total
      val selected = take (last-first) (drop first words)
      val owner = Comma_B32_Raw_Join_Cells.make_shared ctxt session
      val _ = Comma_Proof_Profile.report ("generic rotations shard=" ^ Int.toString shard ^
        " words=" ^ Int.toString (length selected) ^ " total=" ^ Int.toString (length words))
    in map (#rotation_fact owner shift) selected end
end
