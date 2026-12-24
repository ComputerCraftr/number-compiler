theory XOR_Reverse_Octal_Fixed_Marker
  imports Complex_Main
begin

text \<open>Local fixed-marker facts only. The source-digit issuer and the
Python band consumer are separate refinement obligations.\<close>

definition fixed_marker_reflect :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fixed_marker_reflect w k = w - 1 - k"

lemma fixed_marker_reflect_involution:
  assumes "k < w"
  shows "fixed_marker_reflect w (fixed_marker_reflect w k) = k"
  using assms unfolding fixed_marker_reflect_def by presburger

definition fixed_marker_reflect_int :: "int \<Rightarrow> int \<Rightarrow> int" where
  "fixed_marker_reflect_int w k = w - 1 - k"

lemma fixed_marker_reflect_int_involution:
  "fixed_marker_reflect_int w (fixed_marker_reflect_int w k) = k"
  by (simp add: fixed_marker_reflect_int_def)

lemma fixed_marker_closed_carry_interval:
  fixes m p n t :: real
  assumes m: "0 \<le> m" and n: "0 < n" and t: "0 \<le> t" "t \<le> 1"
    and same: "floor (m*p/n) = floor (m*(p+1)/n)"
  shows "floor (m*(p+t)/n) = floor (m*p/n)"
proof -
  have mt0: "0 \<le> m*t" using m t by (intro mult_nonneg_nonneg) auto
  have mt1: "m*t \<le> m"
    using mult_left_mono[OF t(2) m] by (simp only: mult.right_neutral)
  have low: "m*p \<le> m*(p+t)" using mt0 by (simp add: algebra_simps)
  have high: "m*(p+t) \<le> m*(p+1)" using mt1 by (simp add: algebra_simps)
  have lower: "m*p/n \<le> m*(p+t)/n" using low n by (simp add: divide_right_mono)
  have upper: "m*(p+t)/n \<le> m*(p+1)/n" using high n by (simp add: divide_right_mono)
  have "floor (m*p/n) \<le> floor (m*(p+t)/n)" by (rule floor_mono[OF lower])
  moreover have "floor (m*(p+t)/n) \<le> floor (m*(p+1)/n)" by (rule floor_mono[OF upper])
  ultimately show ?thesis using same by linarith
qed

ML \<open>
  val checked = @{thms fixed_marker_reflect_involution fixed_marker_reflect_int_involution fixed_marker_closed_carry_interval};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted fixed-marker local facts";
\<close>

end
