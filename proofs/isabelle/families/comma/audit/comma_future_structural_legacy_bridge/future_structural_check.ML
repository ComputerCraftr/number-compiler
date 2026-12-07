structure Comma_Future_Structural_Instance_Check =
struct
  (* The summary producer supplies the two exact semantic fields and the
     evaluator context for those same functions. The proof object is checked
     against the functions before the context can be used by the row checker. *)
  type summary_source = {
    height: term,
    terminal: term,
    evaluation_context: Proof.context,
    stats: unit -> string
  }

  type engine = {
    context: Proof.context,
    domain_context: Proof.context,
    stats: unit -> string,
    certify: thm -> thm,
    height: term,
    terminal: term,
    semantic_summary: thm option
  }

  fun summary_matches height terminal checked =
    Thm.prop_of checked aconv (HOLogic.mk_Trueprop
      (@{term comma_semantic_summary_checked} $ height $ terminal))

  fun summary_is_admissible height terminal checked =
    summary_matches height terminal checked andalso
      Thm.nprems_of checked = 0 andalso null (Thm.hyps_of checked) andalso
      null (Thm_Deps.all_oracles [checked]) andalso
      not (Thm_Deps.has_skip_proof [checked])

  fun validate_summary ctxt height terminal checked =
    let
      val expected = HOLogic.mk_Trueprop
        (@{term comma_semantic_summary_checked} $ height $ terminal)
    in
      if summary_is_admissible height terminal checked then ()
      else error ("Future structural summary provider does not prove its exact " ^
        "height/terminal functions: " ^ Syntax.string_of_term ctxt expected)
    end

local
  fun assemble ctxt (source: summary_source) semantic_summary =
    let
      val (certify, _) = Comma_Entry_Arithmetic.make_certifier ctxt
      val (n_proc, n_stats) = Comma_Future_Rank_Lookup.selected_table ctxt
        "N" @{thm comma_rank_codes_N_def}
      val (z_proc, z_stats) = Comma_Future_Rank_Lookup.selected_table ctxt
        "Z" @{thm comma_rank_codes_Z_def}
      val domain_context = Comma_Entry_Arithmetic.natural_context ctxt
        |> Simplifier.add_simps
          @{thms comma_future_descent_phase_range_def list_all_Nil_iff
            list_all_Cons_iff upt_rec}
      val context = (#evaluation_context source
        |> Simplifier.add_proc n_proc
        |> Simplifier.add_proc z_proc) |> Simplifier.add_simps
        @{thms comma_future_descent_phase_range_def comma_future_descent_row_def
          comma_summary_boundary_children_def comma_legacy_boundary_semantic_eq comma_fast_total_boundary_def
          comma_decade_summary_resume.simps comma_summary_outcome.simps comma_boundary_states_def
          comma_boundary_valid_def comma_finite_initial_def
          comma_rank_candidate_on_valid_def comma_rank_lookup_def
          comma_rank_lookup_result.case comma_rank_code_at_def
          comma_boundary_kind.simps comma_finite_outcome.case
          nat.case case_nat_numeral pred_numeral_simps comma_legacy_case_one option.case option.map option.inject option.distinct
          list.distinct list.inject list.map concat.simps append.simps
          list_all_Nil_iff list_all_Cons_iff list_ex_Nil_iff list_ex_Cons_iff upt_rec}
      fun stats () = #stats source () ^ " " ^ n_stats () ^ " " ^ z_stats ()
    in
      {context=context, domain_context=domain_context, stats=stats, certify=certify,
       height= #height source, terminal= #terminal source,
       semantic_summary=semantic_summary}: engine
    end

  fun candidate_source ctxt =
    let
      val summary = Comma_Decade_Summary_Kernel.make ctxt
      val source: summary_source = {
        height = @{term comma_decade_rank_candidate_on_valid},
        terminal = @{term comma_decade_terminal_candidate_on_valid},
        evaluation_context= #context summary,
        stats= #stats summary}
    in source end
in
  (* This is the only constructor for a source-backed evaluator. It fails
     closed if the proof names different functions or carries untrusted facts. *)
  fun make_with_summary ctxt (source: summary_source) checked =
    (validate_summary ctxt (#height source) (#terminal source) checked;
     assemble ctxt source (SOME checked))

  (* Explicit old table-backed preview for the opt-in diagnostic smoke. It
     carries no summary proof and cannot be used as a source provider. *)
  fun make_candidate_preview ctxt =
    assemble ctxt (candidate_source ctxt) NONE

  (* Explicitly names the old table-backed structural audit. Its input theorem
     proves the exact candidate functions, but this is not a CRT graph provider. *)
  fun make_legacy_candidate_audit ctxt checked =
    make_with_summary ctxt (candidate_source ctxt) checked

  (* Preserve the old ML entry point for the registered opt-in audit. New
     source-first consumers should use make_with_summary explicitly. *)
  fun make ctxt = make_candidate_preview ctxt
end

  fun range ctxt (engine: engine) (lo,hi) =
    let
      val _ = if 0 <= lo andalso lo <= hi andalso hi <= 924 then ()
        else error "Invalid future structural phase range"
      fun nat n = HOLogic.mk_number @{typ nat} n
      val proposition = HOLogic.mk_Trueprop
        (@{term comma_future_descent_phase_range} $ (#height engine) $ (#terminal engine) $
          @{term comma_rank_candidate_on_valid} $ nat lo $ nat hi)
      val started = Time.now ()
      val theorem = #certify engine (Goal.prove ctxt [] [] proposition
        (fn _ => simp_tac (#domain_context engine) 1 THEN
          ALLGOALS (REPEAT_DETERM o CHANGED o simp_tac (#context engine))))
      val elapsed = Time.toMilliseconds (Time.- (Time.now (), started))
      val _ = if Thm.nprems_of theorem = 0 andalso null (Thm.hyps_of theorem)
          andalso Thm.prop_of theorem aconv proposition
          andalso null (Thm_Deps.all_oracles [theorem])
          andalso not (Thm_Deps.has_skip_proof [theorem]) then ()
        else error "Future structural range is not an exact closed theorem"
      val _ = if getenv "ISABELLE_PROOF_PROFILE_LOG" = "" then () else
        Comma_Fast_Kernel.report
          ("Future structural range lo=" ^ Int.toString lo ^
           " hi=" ^ Int.toString hi ^
           " evaluation_ms=" ^ LargeInt.toString elapsed ^ " " ^ #stats engine ())
    in theorem end
end
