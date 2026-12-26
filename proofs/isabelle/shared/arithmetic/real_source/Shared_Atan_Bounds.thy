theory Shared_Atan_Bounds
  imports Main "HOL.Rat" "HOL.Transcendental"
begin

lemma real_atan_alternating_bounds:
  fixes x :: real
  assumes x: "0 < x" "x \<le> 1"
  shows "(\<Sum>k<2*n. (-1)^k * (1 / real (k*2+1) * x^(k*2+1))) \<le> arctan x"
    "arctan x \<le> (\<Sum>k<2*n+1. (-1)^k * (1 / real (k*2+1) * x^(k*2+1)))"
proof -
  have unit: "\<bar>x\<bar> \<le> 1" using x by simp
  have zero: "(\<lambda>k. 1 / real (k*2+1) * x^(k*2+1)) \<longlonglongrightarrow> 0"
    by (rule zeroseq_arctan_series[OF unit])
  have mono: "monoseq (\<lambda>k. 1 / real (k*2+1) * x^(k*2+1))"
    by (rule monoseq_arctan_series[OF unit])
  have pos: "0 < 1 / real (0*2+1) * x^(0*2+1)" using x by simp
  note alternating = summable_Leibniz(2)[OF zero mono, THEN mp, OF pos, THEN spec, of n]
  note series = arctan_series[OF unit]
  show "(\<Sum>k<2*n. (-1)^k * (1 / real (k*2+1) * x^(k*2+1))) \<le> arctan x"
    using alternating by (simp add: series)
  show "arctan x \<le> (\<Sum>k<2*n+1. (-1)^k * (1 / real (k*2+1) * x^(k*2+1)))"
    using alternating by (simp add: series)
qed

ML \<open>
  val checked = @{thms real_atan_alternating_bounds};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted arctangent bounds";
\<close>
end
