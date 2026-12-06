theory Comma_CRT_Summary_Region_Consumption
  imports Comma_CRT_Synchronized.Comma_CRT_Synchronized
    Comma_CRT_Semantic_Summary.Comma_CRT_Semantic_Summary
begin

text \<open>The summary consumer joins guarded source and recurrence receipts
for two closed regions. The longer return crosses from one source batch
to the next while its receiving region and readers stay fixed.\<close>

lemma comma_crt_summary_sliceI:
  assumes source: "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
    slice (comma_summary_clock_of r) x \<Longrightarrow>
    control (comma_summary_clock_of r) x =
      comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and row: "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
      x \<in> set comma_offset_representatives \<Longrightarrow> slice c x \<Longrightarrow>
      comma_summary_graph_step control summary c x"
    and closed: "\<And>c x y. comma_summary_clock_admitted c \<Longrightarrow>
      x \<in> set comma_offset_representatives \<Longrightarrow> slice c x \<Longrightarrow>
      control c x = Comma_Summary_Cross y \<Longrightarrow>
      region (comma_summary_clock_next c) y"
  shows "comma_crt_summary_slice_checked slice region control summary"
  using assms by (auto simp: comma_crt_summary_slice_checked_def)

lemma comma_crt_next_clock_admitted:
  "comma_summary_clock_admitted (comma_summary_clock_next c)"
  by (simp add: comma_summary_clock_admitted_def comma_summary_clock_next_def)

lemma comma_crt_closed_reader_transport:
  assumes closed: "comma_crt_receiving_closed read scope c"
    and selected: "case_option Comma_Summary_Invalid id (read c) = Comma_Summary_Cross y"
  shows "comma_summary_clock_next c \<in> scope y"
  using closed selected
  by (cases "read c"; auto simp: comma_crt_receiving_closed_def split: comma_summary_control.splits)

lemma comma_crt_slice_row_from_view:
  assumes view: "comma_crt_summary_indexed_view (controls x) (summaries x) summaries c"
    and closed: "comma_crt_receiving_closed (controls x) scope c"
    and present: "\<And>y. controls x c = Some (Comma_Summary_Cross y) \<Longrightarrow>
      comma_summary_clock_next c \<in> scope y \<Longrightarrow>
      summaries y (comma_summary_clock_next c) \<noteq> None"
  shows "comma_summary_graph_step (\<lambda>q i. case_option Comma_Summary_Invalid id (controls i q))
    (\<lambda>q i. case_option fallback id (summaries i q)) c x"
proof -
  obtain response where read: "controls x c = Some response"
    using closed by (cases "controls x c") (auto simp: comma_crt_receiving_closed_def)
  have current: "summaries x c \<noteq> None"
    using view closed present read
    by (cases response; auto simp: comma_crt_receiving_closed_def
      comma_crt_summary_indexed_view_def split: option.splits)
  show ?thesis
  proof (rule comma_crt_summary_indexed_view_selected_sound[OF view])
    show "controls x c =
        Some (case_option Comma_Summary_Invalid id (controls x c))"
      by (simp add: read)
    show "summaries x c = Some (case_option fallback id (summaries x c))"
      using current by (cases "summaries x c") simp_all
    fix y
    assume "case_option Comma_Summary_Invalid id (controls x c) = Comma_Summary_Cross y"
      "y \<in> set comma_offset_representatives"
    then have cross: "controls x c = Some (Comma_Summary_Cross y)"
      using read by auto
    have inside: "comma_summary_clock_next c \<in> scope y"
      using closed cross by (simp add: comma_crt_receiving_closed_def)
    show "summaries y (comma_summary_clock_next c) =
        Some (case_option fallback id (summaries y (comma_summary_clock_next c)))"
      using present[OF cross inside] by (cases "summaries y (comma_summary_clock_next c)") simp_all
  qed
qed

ML_file "crt_summary_region_consumer.ML"

local_setup \<open>Comma_CRT_Summary_Region_Consumer.check\<close>

lemma comma_crt_region_example_physical_macro:
  "comma_boundary_summary_semantics (Comma_Z,2,10) (Comma_Fork_At 4 2)"
proof -
  have valid: "comma_boundary_valid (Comma_Z,2,10)"
    by (simp add: comma_boundary_valid_def)
  have initial: "comma_summary_chart_control (snd (snd (Comma_Z,2,10)))
      (comma_finite_initial (Comma_Z,2,10)) = Comma_Round_Cross (Comma_Entry 1 1 68)"
    using comma_crt_source_boundary_actions(1) by (simp add: comma_finite_initial_def)
  have admitted: "comma_decade_admitted (Comma_Decade ((snd (snd (Comma_Z,2,10))+1) mod 924) 68)"
    by simp
  have receiving: "comma_decade_exact_summary
      (Comma_Decade ((snd (snd (Comma_Z,2,10))+1) mod 924) 68) 1 (Comma_Terminal_Fork 4)"
    using comma_crt_region_example_exact_summary(1) by simp
  show ?thesis
    using comma_crt_source_crossing_summary[OF valid initial admitted receiving]
    by (simp add: numeral_2_eq_2)
qed

lemma comma_crt_region_example_physical_macro_iff:
  "comma_boundary_summary_semantics (Comma_Z,2,10) outcome =
    (outcome = Comma_Fork_At 4 2)"
  using comma_crt_region_example_physical_macro comma_semantic_macro_unique by blast

ML \<open>
  val checked = @{thms comma_crt_region_example_summary_receipts
    comma_crt_region_example_exact_summary comma_crt_region_example_responses_distinct
    comma_crt_region_example_physical_macro_iff};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "source-closed CRT summary consumer" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "CRT summary legacy dependencies"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT region consumer depends on an oracle or skipped proof";
\<close>

end
