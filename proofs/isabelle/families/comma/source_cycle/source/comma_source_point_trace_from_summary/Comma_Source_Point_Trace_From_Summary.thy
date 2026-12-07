theory Comma_Source_Point_Trace_From_Summary
  imports Comma_Symbolic_Source_Point_Trace.Comma_Symbolic_Source_Point_Trace
    Comma_Semantic_Boundary.Comma_Semantic_Boundary
begin

text \<open>A checked exact decade summary determines the canonical Entry
point trace.  The trace records every decisive physical round, including the
924-phase advance at each crossing; its count is not used as a clock or an
occurrence identity.\<close>

lemma comma_decade_exact_summary_source_point_trace:
  assumes summary: "comma_decade_exact_summary s height terminal"
  shows "comma_decade_admitted s \<longrightarrow>
    (\<exists>phase offset. s = Comma_Decade phase offset \<and>
      comma_source_point_trace phase (Comma_Entry 1 0 offset) height terminal)"
  using summary
proof (induction rule: comma_decade_exact_summary.induct)
  case (fork s digit)
  show ?case
  proof (intro impI)
    assume valid: "comma_decade_admitted s"
    obtain phase offset where state: "s = Comma_Decade phase offset"
      by (cases s) auto
    have phase_bound: "phase < 924" using valid by (simp add: state)
    have entry: "comma_round_admitted (Comma_Entry 1 0 offset)"
      using valid by (simp add: state)
    obtain n mid event where close:
      "comma_round_close phase (Comma_Entry 1 0 offset) = (n,mid,event)"
      by (cases "comma_round_close phase (Comma_Entry 1 0 offset)") auto
    have decoded: "comma_decade_decode phase event = Comma_Decade_Fork digit 0"
      using fork.hyps by (simp only: state comma_decade_control.simps close prod.case)
    have no_cross: "\<And>target. comma_decade_decode phase (Comma_Round_Cross target)
        \<noteq> Comma_Decade_Fork digit 0"
      by (case_tac target) simp_all
    have event: "event = Comma_Round_Fork digit 0"
      using decoded no_cross by (cases event) auto
    have decisive:
      "comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset) =
        Comma_Round_Fork digit 0"
      using comma_decisive_endpoint_round_refines_close[OF entry] close event by simp
    have trace:
      "comma_source_point_trace phase (Comma_Entry 1 0 offset) 0
        (Comma_Terminal_Fork digit)"
      by (rule comma_source_point_trace.fork[OF phase_bound decisive])
    show "\<exists>phase offset. s = Comma_Decade phase offset \<and>
        comma_source_point_trace phase (Comma_Entry 1 0 offset) 0
          (Comma_Terminal_Fork digit)"
      using state trace by blast
  qed
next
  case (landmine s)
  show ?case
  proof (intro impI)
    assume valid: "comma_decade_admitted s"
    obtain phase offset where state: "s = Comma_Decade phase offset"
      by (cases s) auto
    have phase_bound: "phase < 924" using valid by (simp add: state)
    have entry: "comma_round_admitted (Comma_Entry 1 0 offset)"
      using valid by (simp add: state)
    obtain n mid event where close:
      "comma_round_close phase (Comma_Entry 1 0 offset) = (n,mid,event)"
      by (cases "comma_round_close phase (Comma_Entry 1 0 offset)") auto
    have decoded: "comma_decade_decode phase event = Comma_Decade_Landmine 0"
      using landmine.hyps by (simp only: state comma_decade_control.simps close prod.case)
    have no_cross: "\<And>target. comma_decade_decode phase (Comma_Round_Cross target)
        \<noteq> Comma_Decade_Landmine 0"
      by (case_tac target) simp_all
    have event: "event = Comma_Round_Landmine 0"
      using decoded no_cross by (cases event) auto
    have decisive:
      "comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset) =
        Comma_Round_Landmine 0"
      using comma_decisive_endpoint_round_refines_close[OF entry] close event by simp
    have trace:
      "comma_source_point_trace phase (Comma_Entry 1 0 offset) 0 Comma_Terminal_Landmine"
      by (rule comma_source_point_trace.landmine[OF phase_bound decisive])
    show "\<exists>phase offset. s = Comma_Decade phase offset \<and>
        comma_source_point_trace phase (Comma_Entry 1 0 offset) 0 Comma_Terminal_Landmine"
      using state trace by blast
  qed
next
  case (crossing s next_state prior terminal)
  show ?case
  proof (intro impI)
    assume valid: "comma_decade_admitted s"
    obtain phase offset where state: "s = Comma_Decade phase offset"
      by (cases s) auto
    obtain next_phase next_offset where next_state:
      "next_state = Comma_Decade next_phase next_offset"
      by (cases next_state) auto
    have phase_bound: "phase < 924" using valid by (simp add: state)
    have control:
      "comma_decade_control (Comma_Decade phase offset) =
        Comma_Decade_Continue (Comma_Decade next_phase next_offset)"
      using crossing.hyps(1) by (simp only: state next_state)
    have valid_state: "comma_decade_admitted (Comma_Decade phase offset)"
      using valid state by simp
    have next_valid: "comma_decade_admitted next_state"
      using comma_decade_control_closed(2)[OF valid_state control refl]
      by (simp only: next_state)
    have next_bound: "next_offset \<le> 90"
      by (rule comma_decade_continue_helix(2)[OF valid_state control])
    obtain n mid event where close:
      "comma_round_close phase (Comma_Entry 1 0 offset) = (n,mid,event)"
      by (cases "comma_round_close phase (Comma_Entry 1 0 offset)") auto
    have entry: "comma_round_admitted (Comma_Entry 1 0 offset)"
      using valid by (simp add: state)
    have decoded: "comma_decade_decode phase event =
        Comma_Decade_Continue (Comma_Decade next_phase next_offset)"
      using control state by (simp only: comma_decade_control.simps close prod.case)
    obtain target where event: "event = Comma_Round_Cross target"
      using decoded by (cases event) (auto split: comma_finite_position.splits if_splits)
    obtain next_offset' where next_target:
      "target = Comma_Entry 1 1 next_offset'" and next_offset'_bound: "next_offset' \<le> 90"
      using comma_round_close_crossing_phase
        [of phase "Comma_Entry 1 0 offset" n mid target] close event entry by auto
    have target_state:
      "Comma_Decade next_phase next_offset =
        Comma_Decade ((phase+1) mod 924) next_offset'"
      using decoded event next_target next_offset'_bound
      by (simp add: comma_decade_decode.simps)
    have target_fields:
      "next_phase = (phase+1) mod 924" "next_offset = next_offset'"
      using target_state by auto
    have decisive:
      "comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset) =
        Comma_Round_Cross (Comma_Entry 1 1 next_offset)"
      using comma_decisive_endpoint_round_refines_close[OF entry]
        close event next_target target_fields by simp
    have child_trace:
      "comma_source_point_trace ((phase+1) mod 924)
        (Comma_Entry 1 0 next_offset) prior terminal"
    proof -
      obtain child_phase child_offset where child:
        "next_state = Comma_Decade child_phase child_offset"
        "comma_source_point_trace child_phase (Comma_Entry 1 0 child_offset) prior terminal"
        using crossing.IH next_valid by blast
      show ?thesis
        using child next_state target_fields by simp
    qed
    have trace:
      "comma_source_point_trace phase (Comma_Entry 1 0 offset) (Suc prior) terminal"
      by (rule comma_source_point_trace.cross[OF phase_bound next_bound decisive child_trace])
    show "\<exists>phase offset. s = Comma_Decade phase offset \<and>
        comma_source_point_trace phase (Comma_Entry 1 0 offset) (Suc prior) terminal"
      using state trace by blast
  qed
qed

theorem comma_decade_exact_summary_source_point_physical_weighted:
  assumes summary: "comma_decade_exact_summary (Comma_Decade phase entry_offset) height terminal"
    and valid: "comma_decade_admitted (Comma_Decade phase entry_offset)"
    and exponent: "5 \<le> p"
    and clock: "phase = p mod 924"
  obtains final_source endpoint path_duration final_duration weight final_position where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (p+height) final_source =
      (final_duration,endpoint,comma_source_trace_terminal_result terminal)"
    "comma_literal_path path_duration (comma_chart_value p (Comma_Entry 1 0 entry_offset))
      (comma_chart_value (p+height) endpoint)"
    "comma_semantic_weighted_round p phase (Comma_Entry 1 0 entry_offset)
      (comma_summary_outcome height terminal) weight final_position"
proof -
  have trace: "comma_source_point_trace phase (Comma_Entry 1 0 entry_offset) height terminal"
    using comma_decade_exact_summary_source_point_trace[OF summary] valid by blast
  have source_admitted: "comma_round_admitted (Comma_Entry 1 0 entry_offset)"
    using valid by simp
  obtain path_duration endpoint final_source final_duration where physical:
      "comma_round_admitted final_source"
      "comma_symbolic_round_receipt (p+height) final_source =
        (final_duration,endpoint,comma_source_trace_terminal_result terminal)"
      "comma_literal_path path_duration (comma_chart_value p (Comma_Entry 1 0 entry_offset))
        (comma_chart_value (p+height) endpoint)"
    by (rule comma_source_point_trace_physical[OF trace exponent source_admitted clock])
  have state: "Comma_Decade phase entry_offset = Comma_Decade ((phase+0) mod 924) entry_offset"
    using valid by simp
  obtain weight final_position where weighted:
      "comma_semantic_weighted_round p phase (Comma_Entry 1 0 entry_offset)
        (comma_summary_outcome (height+0) terminal) weight final_position"
    using comma_decade_exact_summary_weighted[OF summary valid state, of p]
    by blast
  show thesis by (rule that[OF physical]) (use weighted in simp)
qed

ML \<open>
  val bridge = @{thms comma_decade_exact_summary_source_point_trace
    comma_decade_exact_summary_source_point_physical_weighted};
  val _ = if null (Thm_Deps.all_oracles bridge) andalso not (Thm_Deps.has_skip_proof bridge)
    then () else error "Source point trace bridge used an oracle or skipped proof";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source point trace bridge"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
    bridge;
ML \<close>

end
