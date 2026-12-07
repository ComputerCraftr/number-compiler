theory Comma_CRT_Source_Point_Trace_Bridge
  imports Comma_Source_Point_Trace_From_Summary.Comma_Source_Point_Trace_From_Summary
    Comma_CRT_Guarded_Boundary_Action.Comma_Guarded_Boundary_Action
    Comma_CRT_B32_Source_Provider.Comma_CRT_B32_Source_Provider
begin

lemma comma_crt_named_exact_summary:
  assumes valid: "comma_decade_admitted (Comma_Decade phase entry_offset)"
  shows "comma_decade_exact_summary (Comma_Decade phase entry_offset)
    (comma_graph_summary_height comma_crt_checked_summary_reader
      (Comma_Decade phase entry_offset))
    (comma_graph_summary_terminal comma_crt_checked_summary_reader
      (Comma_Decade phase entry_offset))"
proof -
  let ?height = "comma_graph_summary_height comma_crt_checked_summary_reader"
  let ?terminal = "comma_graph_summary_terminal comma_crt_checked_summary_reader"
  have checked: "comma_semantic_summary_checked ?height ?terminal"
    using comma_crt_named_summary_checked .
  have recurrence: "\<And>s. comma_decade_admitted s \<Longrightarrow>
      comma_decade_summary_step ?height ?terminal s"
    using checked by (auto simp: comma_semantic_summary_checked_def)
  have summary: "comma_decade_exact_summary (Comma_Decade phase entry_offset)
      (?height (Comma_Decade phase entry_offset)) (?terminal (Comma_Decade phase entry_offset))"
    by (rule comma_decade_summary_recurrence_sound[OF recurrence valid])
  show ?thesis by (rule summary)
qed

theorem comma_crt_named_source_point_trace:
  assumes valid: "comma_decade_admitted (Comma_Decade phase entry_offset)"
  shows "comma_source_point_trace phase (Comma_Entry 1 0 entry_offset)
    (comma_graph_summary_height comma_crt_checked_summary_reader
      (Comma_Decade phase entry_offset))
    (comma_graph_summary_terminal comma_crt_checked_summary_reader
      (Comma_Decade phase entry_offset))"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade phase entry_offset)
      (comma_graph_summary_height comma_crt_checked_summary_reader
        (Comma_Decade phase entry_offset))
      (comma_graph_summary_terminal comma_crt_checked_summary_reader
        (Comma_Decade phase entry_offset))"
    by (rule comma_crt_named_exact_summary[OF valid])
  show ?thesis
    using comma_decade_exact_summary_source_point_trace[OF summary] valid by blast
qed

theorem comma_crt_named_source_point_physical_weighted:
  assumes valid: "comma_decade_admitted (Comma_Decade phase entry_offset)"
    and exponent: "5 \<le> p"
    and clock: "phase = p mod 924"
  obtains final_source endpoint path_duration final_duration weight final_position where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt
      (p + comma_graph_summary_height comma_crt_checked_summary_reader
        (Comma_Decade phase entry_offset)) final_source =
      (final_duration,endpoint,comma_source_trace_terminal_result
        (comma_graph_summary_terminal comma_crt_checked_summary_reader
          (Comma_Decade phase entry_offset)))"
    "comma_literal_path path_duration (comma_chart_value p (Comma_Entry 1 0 entry_offset))
      (comma_chart_value
        (p + comma_graph_summary_height comma_crt_checked_summary_reader
          (Comma_Decade phase entry_offset)) endpoint)"
    "comma_semantic_weighted_round p phase (Comma_Entry 1 0 entry_offset)
      (comma_summary_outcome
        (comma_graph_summary_height comma_crt_checked_summary_reader
          (Comma_Decade phase entry_offset))
        (comma_graph_summary_terminal comma_crt_checked_summary_reader
          (Comma_Decade phase entry_offset))) weight final_position"
proof -
  have summary: "comma_decade_exact_summary (Comma_Decade phase entry_offset)
      (comma_graph_summary_height comma_crt_checked_summary_reader
        (Comma_Decade phase entry_offset))
      (comma_graph_summary_terminal comma_crt_checked_summary_reader
        (Comma_Decade phase entry_offset))"
    by (rule comma_crt_named_exact_summary[OF valid])
  show thesis
    by (rule comma_decade_exact_summary_source_point_physical_weighted
      [OF summary valid exponent clock]) (rule that)
qed

text \<open>The boundary receipt below keeps the selected first event tied to
the authenticated source program. The resulting weighted macro preserves the
existing ordered prefix and elapsed semantics; the summary alone is not used
to invent an event or a physical prefix.\<close>

theorem comma_crt_guarded_boundary_weighted_action:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and binding: "comma_semantic_port_program_of_source (comma_finite_initial q) = Some program"
    and phase: "snd (snd q) = p mod 924"
    and member: "(support,event) \<in> set (comma_guarded_round_rows program 0 (mask 924))"
    and active: "bit support (snd (snd q))"
    and exponent: "5 \<le> p"
    and resumed: "comma_decade_summary_resume
      (comma_graph_summary_height comma_crt_checked_summary_reader)
      (comma_graph_summary_terminal comma_crt_checked_summary_reader)
      (snd (snd q)) event = Some outcome"
  shows "event = snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q)))"
    and "comma_semantic_macro_defined q"
    and "comma_semantic_total_macro q = outcome"
    and "comma_semantic_total_children q = (case outcome of
        Comma_Landmine_At d \<Rightarrow> []
      | Comma_Fork_At a d \<Rightarrow>
          [(Comma_N,a,(snd (snd q)+d) mod 924),
           (Comma_Z,a,(snd (snd q)+d) mod 924)])"
    and "\<exists>elapsed final_position.
      comma_semantic_weighted_macro p q outcome elapsed final_position"
proof -
  have selected: "\<exists>support. (support,event) \<in>
      set (comma_guarded_round_rows program 0 (mask 924)) \<and>
      bit support (snd (snd q))"
    using member active by blast
  have event_exact:
    "event = snd (snd (comma_symbolic_round_receipt p (comma_finite_initial q)))"
    by (rule iffD1[OF comma_boundary_guarded_round_exact[OF valid binding phase] selected])
  have canonical: "comma_canonical_position_admitted (comma_finite_initial q)"
    using comma_boundary_source_program[OF valid] by blast
  have source_admitted: "comma_round_admitted (comma_finite_initial q)"
    by (rule comma_canonical_position_implies_round_admitted[OF canonical])
  have receipt_control:
    "snd (snd (comma_symbolic_round_receipt p (comma_finite_initial q))) =
      comma_decisive_endpoint_round (p mod 924) (comma_finite_initial q)"
    by (rule comma_symbolic_round_receipt_control)
  have close_control:
    "comma_decisive_endpoint_round (snd (snd q)) (comma_finite_initial q) =
      snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q)))"
    by (rule comma_decisive_endpoint_round_refines_close[OF source_admitted])
  have event_close:
    "event = snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q)))"
    using event_exact receipt_control close_control by (simp only: phase)
  have checked: "comma_semantic_summary_checked
      (comma_graph_summary_height comma_crt_checked_summary_reader)
      (comma_graph_summary_terminal comma_crt_checked_summary_reader)"
    using comma_crt_named_summary_checked .
  have computed: "comma_semantic_total_boundary
      (comma_graph_summary_height comma_crt_checked_summary_reader)
      (comma_graph_summary_terminal comma_crt_checked_summary_reader) q = Some outcome"
    using valid resumed event_close by (simp add: comma_semantic_total_boundary_def)
  have semantics: "comma_boundary_summary_semantics q outcome"
    by (rule comma_semantic_total_boundary_refines[OF checked computed])
  have action_defined: "comma_semantic_macro_defined q"
    by (rule comma_guarded_boundary_action_sound(1)
      [OF valid binding phase member active checked resumed])
  have action_total: "comma_semantic_total_macro q = outcome"
    by (rule comma_guarded_boundary_action_sound(2)
      [OF valid binding phase member active checked resumed])
  have action_children: "comma_semantic_total_children q = (case outcome of
      Comma_Landmine_At d \<Rightarrow> []
    | Comma_Fork_At a d \<Rightarrow>
        [(Comma_N,a,(snd (snd q)+d) mod 924),
         (Comma_Z,a,(snd (snd q)+d) mod 924)])"
    by (rule comma_guarded_boundary_action_sound(3)
      [OF valid binding phase member active checked resumed])
  show event: "event = snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q)))"
    by (rule event_close)
  show defined: "comma_semantic_macro_defined q" by (rule action_defined)
  show total: "comma_semantic_total_macro q = outcome" by (rule action_total)
  show children: "comma_semantic_total_children q = (case outcome of
      Comma_Landmine_At d \<Rightarrow> []
    | Comma_Fork_At a d \<Rightarrow>
        [(Comma_N,a,(snd (snd q)+d) mod 924),
         (Comma_Z,a,(snd (snd q)+d) mod 924)])"
    by (rule action_children)
  show "\<exists>elapsed final_position.
      comma_semantic_weighted_macro p q outcome elapsed final_position"
    by (rule comma_semantic_macro_has_weight[OF semantics exponent phase[symmetric]])
qed

ML \<open>
  val bridge = @{thms comma_crt_named_exact_summary
    comma_crt_named_source_point_trace
    comma_crt_named_source_point_physical_weighted
    comma_crt_guarded_boundary_weighted_action};
  val _ = if null (Thm_Deps.all_oracles bridge) andalso not (Thm_Deps.has_skip_proof bridge)
    then () else error "CRT source point trace bridge used an oracle or skipped proof";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "CRT source point trace bridge"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
    bridge;
ML \<close>

end
