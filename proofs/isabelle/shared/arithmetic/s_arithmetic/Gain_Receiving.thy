theory Gain_Receiving
  imports "HOL-Computational_Algebra.Polynomial" "HOL-Number_Theory.Cong"
begin

text \<open>The supplied innovations are fixed by the source; no assertion
is made about how a future parity word is discovered.\<close>

fun issued_gain_jet :: "int \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> int poly" where
  "issued_gain_jet x forcing 0 = [:x:]"
| "issued_gain_jet x forcing (Suc n) =
    [:3, 1:] * issued_gain_jet x forcing n + [:(2::int)^n * forcing n:]"

lemma issued_gain_jet_expansion:
  "issued_gain_jet x a n =
    [:3,1:]^n * [:x:] +
      (\<Sum>t<n. [:3,1:]^(n-Suc t) * [:(2::int)^t*a t:])"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have factor_step: "[:3,1:] * ([:3,1:]^(n-Suc t) * [:(2::int)^t*a t:]) =
      [:3,1:]^(Suc n-Suc t) * [:(2::int)^t*a t:]" if "t<n" for t
  proof -
    have exponent: "Suc n-Suc t = Suc (n-Suc t)" using that by arith
    show ?thesis unfolding exponent by (simp only: power_Suc mult.assoc)
  qed
  have sums: "[:3,1:] * (\<Sum>t<n. [:3,1:]^(n-Suc t) * [:(2::int)^t*a t:]) =
      (\<Sum>t<n. [:3,1:]^(Suc n-Suc t) * [:(2::int)^t*a t:])"
    unfolding sum_distrib_left
    by (rule sum.cong[OF refl]; simp only: mem_Collect_eq lessThan_iff;
        rule factor_step; assumption)
  show ?case using Suc.IH
    by (simp only: issued_gain_jet.simps sum.lessThan_Suc power_Suc
        diff_Suc_Suc diff_self_eq_0 power_0 mult.left_neutral distrib_left mult.assoc sums add.assoc)
qed

definition gain_poly_cong :: "int \<Rightarrow> int poly \<Rightarrow> int poly \<Rightarrow> bool" where
  "gain_poly_cong m p q \<longleftrightarrow> (\<forall>j. coeff p j mod m = coeff q j mod m)"

lemma gain_poly_cong_refl: "gain_poly_cong m p p"
  by (simp add: gain_poly_cong_def)

lemma gain_poly_cong_linear:
  assumes "gain_poly_cong m p q"
  shows "gain_poly_cong m ([:3,1:] * p) ([:3,1:] * q)"
  using assms
  by (auto simp: gain_poly_cong_def coeff_pCons' simp flip: cong_def
      intro!: cong_add cong_scalar_left split: nat.splits)

lemma gain_forcing_divides:
  fixes w n :: nat and a :: int
  assumes "w \<le> n"
  shows "(2::int)^n * a mod 2^w = 0"
proof -
  have "(2::int)^w dvd 2^n" using assms by (rule le_imp_power_dvd)
  then have "(2::int)^w dvd 2^n*a" by (rule dvd_mult2)
  then show ?thesis by (simp add: dvd_eq_mod_eq_0)
qed

theorem gain_forcing_cutoff:
  "gain_poly_cong ((2::int)^w) (issued_gain_jet x a (w+k))
    ([:3,1:]^k * issued_gain_jet x a w)"
proof (induction k)
  case 0
  then show ?case by (simp add: gain_poly_cong_refl)
next
  case (Suc k)
  have vanish: "(2::int)^(w+k) * a (w+k) mod 2^w = 0"
    by (rule gain_forcing_divides) simp
  have base: "gain_poly_cong ((2::int)^w)
      ([:3,1:] * issued_gain_jet x a (w+k))
      ([:3,1:] * ([:3,1:]^k * issued_gain_jet x a w))"
    using gain_poly_cong_linear[OF Suc.IH] .
  have force: "gain_poly_cong ((2::int)^w)
      ([:3,1:] * issued_gain_jet x a (w+k) + [:(2::int)^(w+k) * a (w+k):])
      ([:3,1:] * issued_gain_jet x a (w+k))"
    unfolding gain_poly_cong_def
  proof (intro allI)
    fix j
    show "coeff ([:3, 1:] * issued_gain_jet x a (w + k) +
        [:(2::int) ^ (w + k) * a (w + k):]) j mod 2 ^ w =
      coeff ([:3, 1:] * issued_gain_jet x a (w + k)) j mod 2 ^ w"
    proof (cases "j=0")
      case True
      show ?thesis
        unfolding True
        by (simp only: coeff_add coeff_pCons_0; subst mod_add_right_eq[symmetric];
            simp only: vanish add.right_neutral)
    next
      case False
      then show ?thesis by (simp add: coeff_pCons')
    qed
  qed
  show ?case
    using base force
    unfolding gain_poly_cong_def
    by (simp only: issued_gain_jet.simps add_Suc_right power_Suc mult.assoc; blast)
qed

lemma gain_binomial_power:
  "coeff ([:3,1:]^k :: int poly) j =
    int (k choose j) * 3^(k-j)"
proof (cases "j \<le> k")
  case True
  then show ?thesis using coeff_linear_poly_power[of j k "3::int" 1] by simp
next
  case False
  have "coeff ([:3,1:]^k :: int poly) j = 0"
    using False by (intro coeff_eq_0) (auto intro!: order_le_less_trans[OF degree_power_le])
  then show ?thesis using False by (simp add: binomial_eq_0)
qed

theorem gain_descending_source_coefficients:
  "coeff (issued_gain_jet x a n) j =
    x*(int (n choose j)*3^(n-j)) +
      (\<Sum>t<n. (2::int)^t*a t *
        (int ((n-Suc t) choose j)*3^(n-Suc t-j)))"
  unfolding issued_gain_jet_expansion
  by (simp add: coeff_sum gain_binomial_power algebra_simps)

theorem gain_descending_prefix_cut:
  "coeff (issued_gain_jet x a n) j mod 2^w =
    (x*(int (n choose j)*3^(n-j)) +
      (\<Sum>t<min n (min w (n-j)). (2::int)^t*a t *
        (int ((n-Suc t) choose j)*3^(n-Suc t-j)))) mod 2^w"
proof -
  let ?L = "min n (min w (n-j))"
  let ?f = "\<lambda>t. (2::int)^t*a t *
    (int ((n-Suc t) choose j)*3^(n-Suc t-j))"
  let ?M = "(2::int)^w"
  have vanished: "?f t mod ?M = 0" if "t<n" "?L \<le> t" for t
  proof (cases "w \<le> t")
    case True
    have dvd: "?M dvd (2::int)^t * a t"
      using gain_forcing_divides[OF True, of "a t"] by (simp add: dvd_eq_mod_eq_0)
    then show ?thesis by (simp add: dvd_eq_mod_eq_0[symmetric])
  next
    case False
    have "n-Suc t < j" using that False by arith
    then show ?thesis by (simp add: binomial_eq_0)
  qed
  have subset: "{..<?L} \<subseteq> {..<n}" by auto
  have reduced: "(\<Sum>t<n. ?f t mod ?M) = (\<Sum>t<?L. ?f t mod ?M)"
  proof (rule sum.mono_neutral_right[OF finite_lessThan subset], rule ballI)
    fix i
    assume member: "i \<in> {..<n} - {..<?L}"
    have "i<n" "?L \<le> i" using member by auto
    then show "?f i mod ?M = 0" by (rule vanished)
  qed
  have sums: "(\<Sum>t<n. ?f t) mod ?M = (\<Sum>t<?L. ?f t) mod ?M"
  proof -
    have "(\<Sum>t<n. ?f t) mod ?M = (\<Sum>t<n. ?f t mod ?M) mod ?M"
      by (rule mod_sum_eq[symmetric])
    also have "... = (\<Sum>t<?L. ?f t mod ?M) mod ?M"
      by (simp only: reduced)
    also have "... = (\<Sum>t<?L. ?f t) mod ?M"
      by (rule mod_sum_eq)
    finally show ?thesis .
  qed
  have con: "[(\<Sum>t<n. ?f t) = (\<Sum>t<?L. ?f t)] (mod ?M)"
    using sums by (simp only: cong_def)
  have "[x*(int (n choose j)*3^(n-j)) + (\<Sum>t<n. ?f t) =
    x*(int (n choose j)*3^(n-j)) + (\<Sum>t<?L. ?f t)] (mod ?M)"
    by (rule cong_add[OF cong_refl con])
  then show ?thesis
    by (simp only: gain_descending_source_coefficients cong_def)
qed

theorem gain_selected_coefficient:
  "coeff (issued_gain_jet x a (w+k)) j mod 2^w =
    (\<Sum>i\<le>j. coeff (issued_gain_jet x a w) i *
       (int (k choose (j-i)) * 3^(k-(j-i)))) mod 2^w"
  using gain_forcing_cutoff[of w x a k]
  by (simp add: gain_poly_cong_def coeff_mult gain_binomial_power mult.commute)

text \<open>The signed seam and transported gain are authenticated by the
cyclic source. These equations preserve odd Collatz gains when supplied.\<close>

lemma cyclic_rotation_signed_offset:
  fixes g Grest a Krest d :: int
  shows "2*(g*Krest+d*a) =
    g*(Grest*a+2*Krest)-(g*Grest-2*d)*a"
  by (simp add: algebra_simps)

lemma cyclic_segment_rotation:
  fixes pre_gain pre_offset post_gain post_offset stride rest_stride :: int
  shows "stride*(pre_gain*post_offset + rest_stride*pre_offset) =
    pre_gain*(post_gain*pre_offset + stride*post_offset) +
      (stride*rest_stride-pre_gain*post_gain)*pre_offset"
  by (simp add: algebra_simps)

lemma cyclic_defect_transport:
  fixes B x K G Kstep y Knext denom D :: int
  assumes D: "D = B*x+K"
    and endpoint: "denom*y = G*x+Kstep"
    and seam: "B*Kstep = G*K-denom*Knext"
  shows "denom*(B*y+Knext) = G*D"
  using assms by (simp add: algebra_simps)

theorem cyclic_normalized_exact:
  fixes B x K G Kstep y Knext denom D :: int
  assumes positive: "denom > 0"
    and D: "D = B*x+K"
    and endpoint: "denom*y = G*x+Kstep"
    and seam: "B*Kstep = G*K-denom*Knext"
    and divides: "denom dvd D"
  shows "B*y = G*(D div denom)-Knext"
proof -
  have identity: "denom*(B*y+Knext) = G*D"
    by (rule cyclic_defect_transport[OF D endpoint seam])
  have quotient: "denom*(D div denom) = D" using divides by simp
  have "denom*(B*y+Knext) = denom*(G*(D div denom))"
    using identity quotient by (simp add: algebra_simps)
  then show ?thesis using positive by simp
qed

theorem cyclic_normalized_modular:
  fixes B x K G Kstep y Knext denom D inverse modulus :: int
  assumes positive: "denom > 0" and modulus: "modulus > 1"
    and D: "D = B*x+K"
    and endpoint: "denom*y = G*x+Kstep"
    and seam: "B*Kstep = G*K-denom*Knext"
    and divides: "denom dvd D"
    and inverse: "(inverse*B) mod modulus = 1"
  shows "y mod modulus =
    (inverse*(G*(D div denom)-Knext)) mod modulus"
proof -
  have exact: "B*y = G*(D div denom)-Knext"
    by (rule cyclic_normalized_exact[OF positive D endpoint seam divides])
  have "(inverse*(B*y)) mod modulus =
      ((inverse*B) mod modulus * y) mod modulus"
    by (simp only: mult.assoc mod_mult_left_eq)
  also have "... = y mod modulus" using inverse by simp
  finally have "(inverse*(B*y)) mod modulus = y mod modulus" .
  then show ?thesis using exact by simp
qed

theorem cyclic_positive_defect_modular:
  fixes k x K G Kstep y Knext denom D inverse modulus :: int
  assumes positive: "denom > 0" and modulus: "modulus > 1"
    and defect: "D = k*x-K"
    and endpoint: "denom*y = G*x+Kstep"
    and seam: "k*Kstep = denom*Knext-G*K"
    and divides: "denom dvd D"
    and inverse: "(inverse*k) mod modulus = 1"
  shows "y mod modulus =
    (inverse*(G*(D div denom)+Knext)) mod modulus"
proof -
  have "denom*(k*y-Knext) = k*(denom*y) - denom*Knext"
    by (simp add: algebra_simps)
  also have "... = k*(G*x+Kstep) - denom*Knext"
    using endpoint by simp
  also have "... = G*(k*x-K)"
    using seam by (simp add: algebra_simps; linarith)
  also have "... = G*D" using defect by simp
  finally have identity: "denom*(k*y-Knext) = G*D" .
  have quotient: "denom*(D div denom) = D" using divides by simp
  have "denom*(k*y-Knext) = denom*(G*(D div denom))"
    using identity quotient by (simp add: algebra_simps)
  then have exact: "k*y = G*(D div denom)+Knext"
    using positive by simp
  have "(inverse*(k*y)) mod modulus =
      ((inverse*k) mod modulus * y) mod modulus"
    by (simp only: mult.assoc mod_mult_left_eq)
  also have "... = y mod modulus" using inverse by simp
  finally show ?thesis using exact by simp
qed

ML \<open>
  val checked = @{thms issued_gain_jet_expansion gain_forcing_cutoff gain_descending_source_coefficients
    gain_selected_coefficient gain_descending_prefix_cut cyclic_rotation_signed_offset cyclic_segment_rotation
    cyclic_defect_transport cyclic_normalized_exact cyclic_normalized_modular
    cyclic_positive_defect_modular};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Gain receiving proof depends on an untrusted proof";
\<close>

end
