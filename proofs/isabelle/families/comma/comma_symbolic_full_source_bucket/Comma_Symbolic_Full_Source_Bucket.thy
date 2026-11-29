theory Comma_Symbolic_Full_Source_Bucket
  imports Comma_Symbolic_Full_Source_Frontier.Comma_Symbolic_Full_Source_Frontier
    Comma_Symbolic_B32_Frontier_Bucket.Comma_Symbolic_B32_Frontier_Bucket
begin

unbundle bit_operations_syntax

lemma comma_full_frontier_set_equiv:
  assumes "set left = set right"
  shows "comma_guarded_phase_equiv (concat (map comma_full_fragment_rows left))
    (concat (map comma_full_fragment_rows right))"
proof -
  have "set (concat (map comma_full_fragment_rows left)) =
    set (concat (map comma_full_fragment_rows right))"
    using assms by auto
  then show ?thesis by (auto simp: comma_guarded_phase_equiv_def)
qed

lemma comma_full_frontier_index_equiv:
  assumes indices: "set indices = {0..<length items}"
  shows "comma_guarded_phase_equiv (concat (map comma_full_fragment_rows items))
    (concat (map comma_full_fragment_rows (map ((!) items) indices)))"
proof (rule comma_full_frontier_set_equiv)
  have image: "set (map ((!) items) indices) = ((!) items) ` {0..<length items}"
    by (simp only: set_map indices)
  have "((!) items) ` {0..<length items} = set items"
    by (auto simp: set_conv_nth)
  with image show "set items = set (map ((!) items) indices)" by simp
qed

lemma comma_full_bucket_equiv:
  "comma_guarded_phase_equiv
    (concat (map (\<lambda>support. comma_guarded_full_round_rows program shift support) guards))
    (comma_guarded_full_round_rows program shift (comma_source_support_union guards))"
proof (induction guards)
  case Nil
  show ?case
    unfolding comma_guarded_phase_equiv_def
    by (simp add: comma_full_round_rows_point)
next
  case (Cons guard guards)
  have append: "comma_guarded_phase_equiv
      (comma_guarded_full_round_rows program shift guard @
        concat (map (\<lambda>support. comma_guarded_full_round_rows program shift support) guards))
      (comma_guarded_full_round_rows program shift guard @
        comma_guarded_full_round_rows program shift (comma_source_support_union guards))"
    by (rule comma_source_phase_append[OF Cons.IH])
  have union: "comma_guarded_phase_equiv
      (comma_guarded_full_round_rows program shift guard @
        comma_guarded_full_round_rows program shift (comma_source_support_union guards))
      (comma_guarded_full_round_rows program shift (guard OR comma_source_support_union guards))"
    by (rule comma_source_phase_sym[OF comma_full_round_support_union])
  show ?case using comma_source_phase_trans[OF append union]
    by (simp only: list.map concat.simps comma_source_support_union.simps)
qed

ML \<open>
  val checked = @{thms comma_full_frontier_set_equiv comma_full_frontier_index_equiv
    comma_full_bucket_equiv};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full source bucket algebra"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "full source buckets use oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "full source buckets skip proof" else ();
\<close>
end
