(* Compact the Stop suffix and reuse an exact already-checked Bad compact.
   Every label separation, append, and compaction equation is kernel checked. *)
structure Comma_Full_Compact_Reuse =
struct
  fun issue ctxt session cid full_source bad_compact =
    let
      val _ = if cid >= 0 andalso cid < 46 then () else error "invalid full compact class"
      val times = Comma_Proof_Profile.make_stage_totals "full_compact_reuse"
        ["classification", "stop_compact", "assembly"]
      fun timed stage work = Comma_Proof_Profile.time_stage times stage work
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of full_source))
      val (full,source) = (case args of [r,a] => if head aconv @{term comma_guarded_phase_equiv}
          then (r,a) else error "full source is not a phase equivalence"
        | _ => error "full source has foreign shape")
      val expected = @{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} cid
      val _ = if source aconv expected andalso null (Thm.hyps_of full_source) andalso
        Thm.nprems_of full_source = 0 andalso null (Thm.tpairs_of full_source) then ()
        else error "full source has wrong class or conditional theorem"
      val (full_head,full_args) = strip_comb full
      val (bad,stops) = (case (full_head,full_args) of
          (Const (name,_),[b,s]) => if name = @{const_name append} then (b,s)
            else error "full source is not Bad appended to Stops"
        | _ => error "full source is not Bad appended to Stops")
      val _ = ignore (HOLogic.dest_list bad)
      val _ = ignore (HOLogic.dest_list stops)
      val compact = @{term comma_sparse_compact}
      val _ = if Thm.term_of (Thm.lhs_of bad_compact) aconv (compact $ bad) andalso
        null (Thm.hyps_of bad_compact) andalso Thm.nprems_of bad_compact = 0 andalso
        null (Thm.tpairs_of bad_compact) then () else error "Bad compact does not match exact prefix"
      val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of bad_compact)))
      val bad_pred = @{term "(\<lambda>rows. list_all (\<lambda>(_,out). comma_guarded_bad out) rows) :: comma_guarded_row \<Rightarrow> bool"}
      val stop_pred = @{term "(\<lambda>rows. list_all (\<lambda>(_,out). \<not> comma_guarded_bad out) rows) :: comma_guarded_row \<Rightarrow> bool"}
      val label_context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms list_all_Nil_iff list_all_Cons_iff prod.case comma_guarded_bad.simps}
      fun classify pred rows = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (pred $ rows))
        (fn _ => simp_tac label_context 1)
      val (bad_labels,stop_labels) = timed "classification" (fn () =>
        (classify bad_pred bad,classify stop_pred stops))
      val disjoint = @{thm comma_sparse_bad_stop_labels_disjoint} OF [bad_labels,stop_labels]
      val split_rule = Drule.infer_instantiate ctxt
        [(("bad",0),Thm.cterm_of ctxt bad),(("stops",0),Thm.cterm_of ctxt stops)]
        @{thm comma_sparse_compact_disjoint_append}
      val split = mk_meta_eq (split_rule OF [disjoint])
      val compiler = Comma_Sparse_Insert_Prefix.make ctxt
      val stop_compact = timed "stop_compact" (fn () => #compact compiler stops)
      val normalized = Comma_Sparse_Insert_Prefix.literal_append (Thm.cterm_of ctxt full)
      val full_literal = Thm.term_of (Thm.rhs_of normalized)
      val normalized_source = Comma_Full_Source_Seed_Vector.normalize_receipt ctxt full_source
      val (_,normalized_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of normalized_source))
      val _ = (case normalized_args of [r,a] => if r aconv full_literal andalso a aconv source
          then () else error "normalized full source changed its request"
        | _ => error "normalized full source has foreign shape")
      val append = Term.head_of @{term "(xs::comma_guarded_row) @ ys"}
      val combined = timed "assembly" (fn () => let
        val source_eq = Thm.combination (Thm.reflexive (Thm.cterm_of ctxt compact)) (Thm.symmetric normalized)
        val append_eq = Thm.combination
          (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt append)) stop_compact) bad_compact
        val final_append = Comma_Sparse_Insert_Prefix.literal_append (Thm.rhs_of append_eq)
      in Thm.transitive source_eq (Thm.transitive split (Thm.transitive append_eq final_append)) end)
      val _ = if Thm.term_of (Thm.lhs_of combined) aconv (compact $ full_literal) andalso
        null (Thm.hyps_of combined) andalso Thm.nprems_of combined = 0 andalso
        null (Thm.tpairs_of combined) then () else error "full compact reuse changed exact request"
      val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of combined)))
      val _ = Output.physical_stderr ("full compact reuse class=" ^ Int.toString cid ^
        " bad_cells=" ^ Int.toString (length (HOLogic.dest_list bad)) ^
        " stop_cells=" ^ Int.toString (length (HOLogic.dest_list stops)) ^ " " ^
        Comma_Proof_Profile.stage_profile_stats times ^ " " ^ #stats compiler () ^ "\n")
    in {source=normalized_source,compact=combined} end
end
