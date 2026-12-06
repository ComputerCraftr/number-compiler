theory Comma_Semantic_Z7_5
  imports Comma_Semantic_Branch_Near.Comma_Semantic_Branch_Near
begin

text \<open>The original Z7 source has an exact terminal Landmine. The checked
chart action, not the old finite witness list, supplies its source authority.\<close>

ML_file "z7_5_source.ML"
local_setup \<open>comma_issue_z7_5_source\<close>

lemma comma_z7_5_round_terminal:
  "snd (snd (comma_round_close 5 (Comma_Entry 7 0 0))) = Comma_Round_Landmine 0"
  using comma_z7_5_chart_terminal by (simp only: comma_summary_chart_control_refines)

lemma comma_z7_5_source_semantics:
  "comma_boundary_summary_semantics (Comma_Z,7,5) (Comma_Landmine_At 0)"
  using comma_z7_5_round_terminal
  by (auto simp: comma_boundary_summary_semantics_iff comma_semantic_round_outcome_def
    comma_finite_initial_def comma_boundary_valid_def)

lemma comma_z7_5_source_outcome:
  "comma_semantic_macro_defined (Comma_Z,7,5)"
  "comma_semantic_total_macro (Comma_Z,7,5) = Comma_Landmine_At 0"
proof -
  show "comma_semantic_macro_defined (Comma_Z,7,5)"
    using comma_z7_5_source_semantics by (auto simp: comma_semantic_macro_defined_def)
  show "comma_semantic_total_macro (Comma_Z,7,5) = Comma_Landmine_At 0"
    by (rule comma_semantic_total_macro_agrees[OF comma_z7_5_source_semantics])
qed

theorem comma_z7_5_source_terminates:
  "comma_semantic_boundary_terminates (Comma_Z,7,5)"
  by (rule comma_semantic_boundary_terminates.terminal[where d=0])
    (simp_all add: comma_boundary_valid_def comma_z7_5_source_outcome)

corollary comma_z7_5_no_infinite_literal_path:
  assumes "5 \<le> p" "p mod 924 = 5"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value (Comma_Z,7,5) p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j))))"
  by (rule comma_semantic_boundary_terminates_literal[OF comma_z7_5_source_terminates])
    (use assms in simp_all)

lemma comma_z7_5_rejects_fork:
  "\<not> comma_boundary_summary_semantics (Comma_Z,7,5) (Comma_Fork_At a d)"
  using comma_semantic_macro_unique[OF comma_z7_5_source_semantics] by auto

lemma comma_z7_5_rejects_wrong_source:
  "comma_finite_initial (Comma_Z,7,5) \<noteq> Comma_Near 7 0 160"
  by (simp add: comma_finite_initial_def)

ML \<open>
  val checked = @{thms comma_z7_5_chart_terminal comma_z7_5_round_terminal
    comma_z7_5_source_semantics comma_z7_5_source_outcome comma_z7_5_source_terminates
    comma_z7_5_no_infinite_literal_path comma_z7_5_rejects_fork comma_z7_5_rejects_wrong_source};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Source-issued Z7" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source-issued Z7"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
