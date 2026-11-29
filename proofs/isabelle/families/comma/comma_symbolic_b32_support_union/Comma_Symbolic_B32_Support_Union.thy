theory Comma_Symbolic_B32_Support_Union
  imports Comma_Symbolic_B32_Sparse_Join.Comma_Symbolic_B32_Sparse_Join
    Comma_Symbolic_B32_Filter.Comma_Symbolic_B32_Filter
begin

unbundle bit_operations_syntax

lemma comma_guarded_bad_round_rows_point:
  assumes phase: "phase < 924"
  shows "(\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift support) \<and> bit g phase) =
    (bit support phase \<and> out = comma_guard_round_result
      (comma_semantic_phase_program_round phase program shift) \<and> comma_guarded_bad out)"
proof -
  have mapped: "(\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift support) \<and> bit g phase) =
    (comma_guarded_bad out \<and> (\<exists>raw. comma_guard_round_result raw = out \<and>
      (\<exists>g. (g,raw) \<in> set (comma_guarded_round_rows program shift support) \<and> bit g phase)))"
    by (auto simp: comma_guarded_bad_round_rows_def comma_guarded_bad_rows_def image_iff split: prod.splits)
  show ?thesis unfolding mapped
    using comma_guarded_round_rows_point[OF phase, of _ program shift support] by auto
qed

lemma comma_guarded_bad_round_support_union:
  "comma_guarded_phase_equiv (comma_guarded_bad_round_rows program shift (a OR b))
    (comma_guarded_bad_round_rows program shift a @ comma_guarded_bad_round_rows program shift b)"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have append: "(\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift a @
      comma_guarded_bad_round_rows program shift b) \<and> bit g phase) =
    ((\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift a) \<and> bit g phase) \<or>
     (\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift b) \<and> bit g phase))"
    by auto
  show "(\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift (a OR b)) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (comma_guarded_bad_round_rows program shift a @
      comma_guarded_bad_round_rows program shift b) \<and> bit g phase)"
    unfolding append comma_guarded_bad_round_rows_point[OF phase] bit_or_iff by blast
qed

ML \<open>
  val checked = @{thms comma_guarded_bad_round_rows_point comma_guarded_bad_round_support_union};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source support union"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "source support union depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "source support union contains skipped proofs" else ();
\<close>
end
