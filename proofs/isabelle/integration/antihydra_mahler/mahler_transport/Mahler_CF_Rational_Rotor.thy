theory Mahler_CF_Rational_Rotor
  imports Main
begin

text \<open>The equality of the cross-multiplied endpoint differences checks the
same physical and proposed wrap at one step. Neither the wrap history nor a
phase label supplies this equality.\<close>

lemma cf_rotor_matching_drive_step:
  fixes gain q d a r physical_wrap rotor_wrap :: int
  assumes "q \<noteq> 0" "d \<noteq> 0"
  shows "q * (gain*a - d*physical_wrap) - d * (gain*r - q*rotor_wrap) =
      gain * (q*a - d*r) \<longleftrightarrow> physical_wrap = rotor_wrap"
  using assms by (simp add: algebra_simps mult_eq_0_iff; blast)


text \<open>The signed threshold search moves backward through the inverse
phase. Each capacity is monotone in the distance from the terminal cut.\<close>

lemma cf_rotor_lower_capacity:
  fixes q r previous wrap power :: int
  assumes "0 \<le> q" "0 \<le> power" "0 \<le> wrap"
    and seam: "5*previous = r + wrap*q"
  shows "r*power \<le> previous*(5*power)"
proof -
  have identity: "previous*(5*power) = r*power + (wrap*q)*power"
    using seam by (simp add: algebra_simps)
  have "0 \<le> (wrap*q)*power" using assms by simp
  then show ?thesis using identity by linarith
qed

lemma cf_rotor_upper_capacity:
  fixes q r previous wrap power :: int
  assumes "0 \<le> q" "0 \<le> power" "wrap \<le> 4"
    and seam: "5*previous = r + wrap*q"
  shows "(q-r)*power \<le> (q-previous)*(5*power)"
proof -
  have identity:
    "(q-previous)*(5*power) = (q-r)*power + ((4-wrap)*q)*power"
    using seam by (simp add: algebra_simps)
  have "0 \<le> ((4-wrap)*q)*power" using assms by simp
  then show ?thesis using identity by linarith
qed

text \<open>The signed endpoint defect is tested against both boundaries of
an exact quotient. The strict upper boundary and inclusive lower boundary
also apply to negative defects.\<close>

lemma cf_rotor_signed_threshold:
  fixes q power x defect :: int
  assumes positive: "0 < q" "0 < power"
  shows "(x*power + defect) div (q*power) = x div q \<longleftrightarrow>
    0 \<le> (x mod q)*power + defect \<and>
    (x mod q)*power + defect < q*power"
proof -
  let ?remaining = "(x mod q)*power + defect"
  let ?modulus = "q*power"
  have modulus: "0 < ?modulus" using positive by simp
  have split: "x = q*(x div q) + x mod q"
    using div_mult_mod_eq[of x q] by (simp add: mult.commute)
  have lifted: "x*power = (q*(x div q) + x mod q)*power"
    by (rule arg_cong[where f="\<lambda>v. v*power", OF split])
  have expansion:
    "(q*(x div q) + x mod q)*power = ?modulus*(x div q) + (x mod q)*power"
    by (simp only: algebra_simps)
  have decomposition: "x*power + defect = ?modulus*(x div q) + ?remaining"
    using lifted expansion by linarith
  show ?thesis
  proof
    assume "(x*power + defect) div ?modulus = x div q"
    then have "?remaining = (x*power + defect) mod ?modulus"
      using decomposition div_mult_mod_eq[of "x*power + defect" ?modulus]
      by (simp add: algebra_simps)
    then show "0 \<le> ?remaining \<and> ?remaining < ?modulus"
      using pos_mod_sign[of ?modulus "x*power + defect"]
        pos_mod_bound[of ?modulus "x*power + defect"] modulus by simp
  next
    assume "0 \<le> ?remaining \<and> ?remaining < ?modulus"
    then show "(x*power + defect) div ?modulus = x div q"
      by (intro int_div_pos_eq[OF decomposition]) simp_all
  qed
qed

ML \<open>
  val checked = @{thms cf_rotor_matching_drive_step cf_rotor_lower_capacity
    cf_rotor_upper_capacity cf_rotor_signed_threshold};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Rational rotor depends on an untrusted proof";
\<close>

end
