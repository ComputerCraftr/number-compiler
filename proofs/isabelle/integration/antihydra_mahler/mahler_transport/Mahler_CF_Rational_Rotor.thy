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

text \<open>A relative inlet is a signed displacement, not a second
absolute phase. The wrap threshold is part of the authenticated source guard.\<close>

lemma cf_relative_inlet_difference:
  fixes y delta modulus :: int
  assumes "0 < modulus" "0 \<le> y" "y < modulus"
    "0 \<le> delta" "delta < modulus"
  shows "(y+delta) mod modulus - y =
    delta - (if modulus-delta \<le> y then modulus else 0)"
proof (cases "modulus-delta \<le> y")
  case True
  then have "modulus \<le> y+delta" "y+delta < 2*modulus"
    using assms by linarith+
  then have bounds: "0 \<le> y+delta-modulus" "y+delta-modulus < modulus"
    by linarith+
  have "(y+delta) mod modulus = ((y+delta-modulus)+modulus) mod modulus"
    by simp
  also have "... = (y+delta-modulus) mod modulus" by simp
  also have "... = y+delta-modulus"
    by (rule mod_pos_pos_trivial[OF bounds])
  finally have "(y+delta) mod modulus = y+delta-modulus" .
  then show ?thesis using True by simp
next
  case False
  then have "0 \<le> y+delta" "y+delta < modulus"
    using assms by linarith+
  then have "(y+delta) mod modulus = y+delta"
    by (rule mod_pos_pos_trivial)
  then show ?thesis using False by simp
qed

text \<open>For the settled four-place source the two-bit inlet advances by
one. This is a bounded physical row fact, not a general additive clock.\<close>

lemma cf_pow5_cut4_inlet_step:
  fixes y :: nat
  assumes "y < 4"
  shows "(5*(1+4*y)) mod 16 = 1+4*((y+1) mod 4)"
proof -
  have "y=0 \<or> y=1 \<or> y=2 \<or> y=3" using assms by arith
  then show ?thesis by auto
qed

lemma cf_pow5_cut4_state:
  "(5::nat)^n mod 16 = 1 + 4*(n mod 4)"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have bound: "n mod 4 < 4" by simp
  have "(5::nat)^(Suc n) mod 16 = (5 * (5^n mod 16)) mod 16"
    by (simp add: power_Suc mod_mult_right_eq)
  also have "... = 1 + 4*((n mod 4 + 1) mod 4)"
    using Suc.IH cf_pow5_cut4_inlet_step[OF bound] by simp
  also have "... = 1 + 4*((Suc n) mod 4)"
    by (simp only: Suc_eq_plus1 mod_add_left_eq)
  finally show ?case .
qed

lemma cf_pow5_cut4_physical_source:
  "(5::nat)^(4+n) mod 10000 = 625*(1+4*(n mod 4))"
proof -
  have scaled: "(625 * (5::nat)^n) mod (625*16) = 625*(5^n mod 16)"
    by (rule mod_mult_mult1)
  have "(5::nat)^(4+n) mod 10000 = 625*(5^n mod 16)"
    using scaled by (simp add: power_add)
  then show ?thesis by (simp add: cf_pow5_cut4_state)
qed

lemma cf_pow5_cut4_decimal_row:
  fixes y :: nat
  assumes "y < 4"
  shows "625*(1+4*y) = 1000*((5*y+1) div 2) + (if even y then 625 else 125)"
proof -
  have "y=0 \<or> y=1 \<or> y=2 \<or> y=3" using assms by arith
  then show ?thesis by auto
qed

text \<open>Ordered first-order jets discard only the multiple of 25.
The ordered surrounding matrices and their source binding remain separate.\<close>

lemma cf_mod25_jet_scalar_product:
  fixes u v a b :: int
  shows "((u+5*a)*(v+5*b)) mod 25 = (u*v + 5*(a*v+u*b)) mod 25"
proof -
  have "(u+5*a)*(v+5*b) = (u*v+5*(a*v+u*b)) + 25*(a*b)"
    by algebra
  then show ?thesis by simp
qed

lemma cf_dyadic_rotor_inlet_projection:
  fixes outer inner t advance :: nat
  assumes "inner dvd outer"
  shows "((5::nat)^t mod outer * 5^advance) mod inner =
    5^(t+advance) mod inner"
proof -
  have projection: "((5::nat)^t mod outer) mod inner = 5^t mod inner"
    by (rule mod_mod_cancel[OF assms])
  show ?thesis unfolding power_add
    using projection by (metis mod_mult_left_eq)
qed

lemma cf_dyadic_half_inlet_transport:
  fixes h j :: int
  shows "((2*j+1)*(1+h)) mod (2*h) = ((2*j+1)+h) mod (2*h)"
proof -
  have "((2*j+1)*(1+h)) = ((2*j+1)+h) + j*(2*h)"
    by algebra
  then show ?thesis by simp
qed

ML \<open>
  val checked = @{thms cf_rotor_matching_drive_step cf_rotor_lower_capacity
    cf_rotor_upper_capacity cf_rotor_signed_threshold cf_relative_inlet_difference
    cf_mod25_jet_scalar_product cf_pow5_cut4_inlet_step
    cf_pow5_cut4_decimal_row cf_pow5_cut4_state
    cf_pow5_cut4_physical_source cf_dyadic_rotor_inlet_projection
    cf_dyadic_half_inlet_transport};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Rational rotor depends on an untrusted proof";
\<close>

end
