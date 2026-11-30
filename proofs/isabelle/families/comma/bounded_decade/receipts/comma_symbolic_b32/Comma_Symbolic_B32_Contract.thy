theory Comma_Symbolic_B32_Contract
  imports Comma_Source_Guarded_Join.Comma_Source_Bad_Guard
begin

text \<open>The guarded level contains the exact ordered action. The completion
certificate is kept as an explicit premise until the concrete level has been
checked by the kernel. Its elapsed field counts completed decades, while the
terminal retains the selected Fork or Landmine label. Physical transition
weights are owned by the source occurrence refinement.\<close>

lemma comma_guarded_bad_empty_stop:
  assumes exact: "comma_guarded_rows_exact rows action"
    and empty: "comma_guarded_bad_rows rows = []"
    and phase: "phase < 924"
  shows "\<exists>elapsed terminal. action phase = Comma_Guarded_Stop elapsed terminal"
proof -
  have selected: "\<exists>guard. (guard, action phase) \<in> set rows \<and> bit guard phase"
    using exact phase by (auto simp: comma_guarded_rows_exact_def)
  then obtain guard where member: "(guard, action phase) \<in> set rows" by blast
  have "\<not> comma_guarded_bad (action phase)"
  proof
    assume bad: "comma_guarded_bad (action phase)"
    have "(guard, action phase) \<in> set (comma_guarded_bad_rows rows)"
      using member bad by (simp add: comma_guarded_bad_rows_def)
    with empty show False by simp
  qed
  then show ?thesis by (cases "action phase") auto
qed

lemma comma_guarded_level_bad_empty_stop:
  assumes empty: "comma_guarded_bad_levels k = replicate 46 []"
    and cid: "cid < 46" and phase: "phase < 924"
  shows "\<exists>elapsed terminal. comma_guarded_source_action k cid phase =
    Comma_Guarded_Stop elapsed terminal"
proof -
  have mapped: "map comma_guarded_bad_rows (comma_guarded_source_levels k) = replicate 46 []"
    using empty comma_guarded_bad_levels_correspond[of k] by simp
  have at: "map comma_guarded_bad_rows (comma_guarded_source_levels k) ! cid =
    replicate 46 [] ! cid"
    by (rule arg_cong[OF mapped])
  have bad: "comma_guarded_bad_rows (comma_guarded_source_levels k ! cid) = []"
    using at cid by (simp add: comma_guarded_source_level_size nth_map)
  show ?thesis
    by (rule comma_guarded_bad_empty_stop
        [OF comma_guarded_source_levels_exact[OF cid] bad phase])
qed

ML \<open>
  val checked = @{thms comma_guarded_bad_empty_stop comma_guarded_level_bad_empty_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Guarded B32 certificate consumer" Comma_Proof_Dependency_Audit.symbolic_release_paths checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in B32 contract";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped B32 contract" else ();
\<close>
end
