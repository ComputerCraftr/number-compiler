theory Comma_CRT_Guarded_Stop_Laws
  imports Comma_Semantic_Total_Macro.Comma_Semantic_Total_Macro
    Comma_Guarded_Orbit_Transport.Comma_Guarded_Orbit_Transport
begin

lemma comma_crt_b32_from_summary:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and bounds: "\<And>s. comma_graph_summary_height summary s \<le> 26"
    and valid: "comma_decade_admitted s"
  shows "comma_decade_block_power 5 s = Comma_Block_Stop (comma_graph_summary_height summary s)
      (comma_graph_summary_terminal summary s)"
proof -
  let ?height = "comma_graph_summary_height summary"
  let ?terminal = "comma_graph_summary_terminal summary"
  let ?classifier = "\<lambda>s. (?height s,?terminal s)"
  have classifier: "comma_decade_residual_classifier_ok ?classifier"
    using checked by (simp add: comma_decade_residual_classifier_ok_def comma_semantic_summary_checked_def)
  show ?thesis by (rule comma_residual_classifier_B32[OF classifier valid refl bounds])
qed

lemma comma_crt_totality_from_summary:
  assumes checked: "comma_semantic_summary_checked height terminal"
    and bounded: "\<And>s. height s \<le> 26" and valid: "comma_decade_admitted s"
  shows "\<exists>k\<le>27. comma_decade_finishes s k"
proof -
  have steps: "\<And>q. comma_decade_admitted q \<Longrightarrow> comma_decade_summary_step height terminal q"
    using checked by (simp add: comma_semantic_summary_checked_def)
  have exact: "comma_decade_exact_summary s (height s) (terminal s)"
    by (rule comma_decade_summary_recurrence_sound[OF steps valid])
  show ?thesis
  proof (rule exI[where x="Suc (height s)"], rule conjI)
    show "Suc (height s) \<le> 27" using bounded[of s] by arith
    show "comma_decade_finishes s (Suc (height s))"
      by (rule comma_decade_exact_summary_finishes[OF exact])
  qed
qed

lemma comma_crt_boundary_defined_from_summary:
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
  shows "comma_semantic_macro_defined q"
  using comma_semantic_total_boundary_checked[OF checked valid]
  unfolding comma_semantic_macro_defined_def by blast

lemma comma_crt_guarded_stop_from_summary:
  assumes summary: "\<And>s. comma_decade_admitted s \<Longrightarrow>
      comma_decade_block_power 5 s = Comma_Block_Stop (height s) (terminal s)"
    and source: "i < 46" "r < 924"
  defines "s \<equiv> Comma_Decade r (comma_offset_representatives ! i)"
  shows "comma_guarded_source_action 5 i r = Comma_Guarded_Stop (height s) (terminal s)"
proof -
  have root: "comma_offset_representatives ! i \<le> 90"
    "comma_offset_orbit (comma_offset_representatives ! i) = i"
    by (rule comma_orbit_representative_index[OF source(1)])+
  have valid: "comma_decade_admitted s" using root(1) source(2) by (simp add: s_def)
  have word_raw: "comma_word_project comma_offset_orbit (comma_decade_block_power 5 s) =
      comma_orbit_word 5 r (comma_offset_orbit (comma_offset_representatives ! i))"
    using valid unfolding s_def by (rule comma_orbit_word_refines)
  have word: "comma_orbit_word 5 r i = Comma_Word_Stop (height s) (terminal s)"
    using word_raw by (simp only: root(2) summary[OF valid] comma_word_project.simps)
  have source_word: "comma_guarded_source_action 5 i r =
      comma_guarded_word_result (comma_orbit_word 5 r i)"
    by (rule comma_guarded_source_orbit[OF source(2)])
  show ?thesis by (simp only: source_word word comma_guarded_word_result.simps)
qed

ML \<open>
  val checked = @{thms comma_crt_b32_from_summary comma_crt_totality_from_summary
    comma_crt_boundary_defined_from_summary comma_crt_guarded_stop_from_summary};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "checked summary to guarded stops"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Guarded stop laws depend on an oracle or skipped proof";
\<close>

end
