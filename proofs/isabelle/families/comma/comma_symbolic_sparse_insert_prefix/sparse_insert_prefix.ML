(* A host search proposes the first matching literal label. A kernel proof
   checks all earlier label inequalities and the one exact bitwise union. *)
structure Comma_Sparse_Insert_Prefix =
struct
  (* Rewrite only the already-literal append spine, leaving the inserted
     cell and suffix terms untouched. The two list rules are kernel facts. *)
  fun literal_append ct =
    let
      val (head,args) = strip_comb (Thm.term_of ct)
      val prefix = (case (head,args) of
          (Const (name,_),[left,_]) => if name = @{const_name append} then left
            else error "expected literal append"
        | _ => error "expected literal append")
      val (rule,more) = (case strip_comb prefix of
          (Const (name,_),[]) => if name = @{const_name Nil} then (@{thm append.simps(1)},false)
            else error "append prefix is not literal Nil"
        | (Const (name,_),[_,_]) => if name = @{const_name Cons} then (@{thm append.simps(2)},true)
            else error "append prefix is not literal Cons"
        | _ => error "append prefix is not a literal list")
      val step = Conv.rewr_conv (rule RS @{thm eq_reflection}) ct
    in if more then Thm.transitive step (Conv.arg_conv literal_append (Thm.rhs_of step))
      else step end
  fun make ctxt =
    let
      val rowT = @{typ comma_guarded_row}
      val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val times = Comma_Proof_Profile.make_stage_totals "sparse_prefix_compact"
        ["fold_unfold", "insertion", "assembly", "host_scan", "label_proof",
          "mask_union", "lhs_normalize", "rhs_normalize"]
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
          val (prefix,found) = timed "host_scan" (fn () => split [] (HOLogic.dest_list row))
          val prefix_term = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} prefix
          val predicate = @{term "(\<lambda>prefix out. list_all (\<lambda>(_,result). result \<noteq> out) prefix) :: comma_guarded_row \<Rightarrow> comma_guarded_decade \<Rightarrow> bool"}
          val clean = timed "label_proof" (fn () =>
            Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (predicate $ prefix_term $ out))
              (fn _ => simp_tac labels 1))
          val instances = [(("prefix",0),Thm.cterm_of ctxt prefix_term),
            (("out",0),Thm.cterm_of ctxt out),(("bits",0),Thm.cterm_of ctxt bits)]
          val raw = (case found of
              NONE => Drule.infer_instantiate ctxt instances @{thm comma_sparse_insert_absent_prefix} OF [clean]
            | SOME (matched,rest) =>
                let
                  val (guard,_) = HOLogic.dest_prod matched
                  val suffix = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} rest
                  val union = timed "mask_union" (fn () => #theorem (#mask_or masks bits guard))
                  val merged = Thm.term_of (Thm.rhs_of union)
                  val theorem = Drule.infer_instantiate ctxt
                    (instances @ [(("guard",0),Thm.cterm_of ctxt guard),
                      (("merged",0),Thm.cterm_of ctxt merged),
                      (("suffix",0),Thm.cterm_of ctxt suffix)]) @{thm comma_sparse_insert_first_match_value}
                in theorem OF [clean,union RS @{thm meta_eq_to_obj_eq}] end)
          val eq = raw RS @{thm eq_reflection}
          val lhs = timed "lhs_normalize" (fn () =>
            (case found of NONE => Conv.all_conv (Thm.lhs_of eq)
              | SOME _ => Conv.arg_conv literal_append (Thm.lhs_of eq)))
          val rhs = timed "rhs_normalize" (fn () => literal_append (Thm.rhs_of eq))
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
          val total = length cells
          val descent = Unsynchronized.ref 0
          val completed = Unsynchronized.ref 0
          fun report phase count = Comma_Proof_Profile.report
            ("sparse_prefix_progress phase=" ^ phase ^ " input_cells=" ^ Int.toString total ^
              " count=" ^ Int.toString count ^ " " ^ Comma_Proof_Profile.stage_profile_stats times)
          val _ = report "start" 0
          val literal_row = Thm.cterm_of ctxt row
          val empty = @{cterm "[] :: comma_guarded_row"}
          val fold = @{cterm "foldr comma_sparse_insert"}
          val insert_head = @{cterm comma_sparse_insert}
          val nil_rule = @{thm comma_sparse_foldr_applied_nil} RS @{thm eq_reflection}
          val cons_rule = @{thm comma_sparse_foldr_applied_cons} RS @{thm eq_reflection}
          fun fold_request suffix = Thm.apply (Thm.apply fold suffix) empty
          fun loop suffix [] = timed "fold_unfold" (fn () =>
                Conv.rewr_conv nil_rule (fold_request suffix))
            | loop suffix (cell::rest) =
                let
                  val _ = descent := !descent + 1
                  val _ = if !descent mod 32 = 0 orelse !descent = total
                    then report "fold-descent" (!descent) else ()
                  val step = timed "fold_unfold" (fn () =>
                    Conv.rewr_conv cons_rule (fold_request suffix))
                  val tail = loop (Thm.dest_arg suffix) rest
                  val previous = Thm.term_of (Thm.rhs_of tail)
                  val certified_cell = Thm.dest_arg (Thm.dest_fun suffix)
                  val lifted = Thm.combination
                    (Thm.reflexive (Thm.apply insert_head certified_cell)) tail
                  val chosen = timed "insertion" (fn () => insert cell previous)
                  val result = timed "assembly" (fn () => Thm.transitive step (Thm.transitive lifted chosen))
                  val _ = completed := !completed + 1
                  val _ = if !completed mod 16 = 0 orelse !completed = total
                    then report "insert-complete" (!completed) else ()
                in result end
          val definition = Conv.rewr_conv (mk_meta_eq @{thm comma_sparse_compact_def})
            (Thm.apply @{cterm comma_sparse_compact} literal_row)
          val result = Thm.transitive definition (loop literal_row cells)
          val _ = if Thm.term_of (Thm.lhs_of result) aconv (@{term comma_sparse_compact} $ row) andalso
            null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
            null (Thm.tpairs_of result) then () else error "prefix compact changed exact request"
          val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
          val _ = report "complete" (!completed)
        in result end
    in {insert=insert,compact=compact,stats=fn () => Comma_Proof_Profile.stage_profile_stats times} end
end
