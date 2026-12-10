theory Comma_CRT_Checked_Stop_Provider
  imports Comma_CRT_Compact_Summary.Comma_CRT_Compact_Summary
    Comma_CRT_Guarded_Stop_Laws.Comma_CRT_Guarded_Stop_Laws
begin

lemmas comma_crt_b32_stop =
  comma_crt_b32_from_summary[OF comma_crt_named_summary_checked comma_crt_named_summary_height]

lemmas comma_crt_source_boundary_checked =
  comma_semantic_total_boundary_checked[OF comma_crt_named_summary_checked]

lemmas comma_crt_decade_totality =
  comma_crt_totality_from_summary[OF comma_crt_named_summary_checked comma_crt_named_summary_height]

lemmas comma_crt_boundary_semantic_macro_defined =
  comma_crt_boundary_defined_from_summary[OF comma_crt_named_summary_checked]

lemmas comma_crt_guarded_source_stop =
  comma_crt_guarded_stop_from_summary[OF comma_crt_b32_stop]

lemma comma_crt_b32_excludes_live_invalid:
  assumes "comma_decade_admitted s"
  shows "comma_decade_block_power 5 s \<noteq> Comma_Block_Invalid \<and>
    (\<forall>t. comma_decade_block_power 5 s \<noteq> Comma_Block_Live t)"
  using comma_crt_b32_stop[OF assms] by auto

lemmas comma_crt_named_exact_source_action =
  comma_crt_exact_source_action_from_summary[OF comma_crt_named_summary_checked]

ML \<open>
  val checked = @{thms comma_crt_b32_stop comma_crt_b32_excludes_live_invalid
    comma_crt_source_boundary_checked comma_crt_decade_totality
    comma_crt_boundary_semantic_macro_defined comma_crt_guarded_source_stop
    comma_crt_named_exact_source_action};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued CRT checked stop"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT checked Stop provider used an oracle or skipped proof";
\<close>
end
