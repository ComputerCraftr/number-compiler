theory Double_Reverse_Height_Stream
  imports Double_Reverse_Height_Mask.Double_Reverse_Height_Mask
begin

text \<open>Reading the decimal digits of the exact floor in reverse order
gives the same threshold prefix as reading the infinite source from the left.\<close>

lemma decimal_floor_step:
  fixes x :: real
  shows "floor (10*x) div 10 = floor x"
proof -
  have lo: "10 * floor x \<le> floor (10*x)"
    by (rule le_floor_iff[THEN iffD2]) simp
  have hi: "floor (10*x) < 10 * (floor x + 1)"
    by (rule floor_less_iff[THEN iffD2], simp only: of_int_mult of_int_numeral, rule mult_strict_left_mono, rule floor_correct[THEN conjunct2], simp)
  show ?thesis using lo hi by presburger
qed

lemma source_floor_mask:
  fixes i n :: nat
  defines "x \<equiv> 2^i * sqrt 2"
  shows "height_mask_digits n (nat (floor (10^n * x))) = height_prefix i n"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  let ?z = "floor (10^(Suc n) * x)"
  have nn: "0 \<le> ?z" unfolding x_def by (simp add: mult_nonneg_nonneg)
  have eq: "?z div 10 = floor (10^n * x)"
    using decimal_floor_step[of "10^n*x"] by (simp only: power_Suc mult.assoc)
  have div: "nat ?z div 10 = nat (floor (10^n * x))"
    using nat_div_distrib[OF nn, of 10] eq by simp
  have units: "nat ?z mod 10 = source_digit x n"
  proof -
    have "int (nat ?z mod 10) = int (source_digit x n)"
      using nn by (simp add: source_digit_position of_nat_mod)
    then show ?thesis by simp
  qed
  show ?case by (simp only: height_mask_digits.simps height_prefix.simps units div Suc.IH,
    simp only: height_bits_def comp_apply x_def threshold5_digit_def add.commute)
qed

lemma source_bracket_floor:
  fixes z i :: nat
  assumes lo: "z^2 < 2*(2^i*10^999)^2" and hi: "2*(2^i*10^999)^2 < (z+1)^2"
  shows "floor (10^999 * (2^i * sqrt 2)) = int z"
proof -
  let ?x = "(10::real)^999 * (2^i * sqrt 2)"
  have sq: "?x^2 = 2*(2^i*10^999)^2"
    by (simp only: power_mult_distrib real_sqrt_pow2[of 2, OF zero_le_numeral] mult_ac)
  have cast: "real a < real b" if "a<b" for a b using that by simp
  have l: "(real z)^2 < ?x^2" using cast[OF lo] by (simp only: sq of_nat_power of_nat_mult of_nat_numeral)
  have h: "?x^2 < (real z + 1)^2" using cast[OF hi] by (simp only: sq of_nat_power of_nat_mult of_nat_numeral of_nat_add of_nat_1)
  have pos: "0 \<le> ?x" by (intro mult_nonneg_nonneg zero_le_power; simp)
  have lower: "real z < ?x"
  proof (rule ccontr)
    assume "\<not> real z < ?x"
    then have le: "?x \<le> real z" by (simp only: not_less)
    show False by (rule notE[OF not_le[THEN iffD2, OF l]], rule power_mono[OF le pos])
  qed
  have upper: "?x < real z + 1"
  proof (rule ccontr)
    assume "\<not> ?x < real z + 1"
    then have le: "real z + 1 \<le> ?x" by (simp only: not_less)
    have nn: "0 \<le> real z + 1" by simp
    show False by (rule notE[OF not_le[THEN iffD2, OF h]], rule power_mono[OF le nn])
  qed
  show ?thesis using less_imp_le[OF lower] upper by (simp only: floor_eq_iff of_int_of_nat_eq of_int_add of_int_1; blast)
qed

lemma mask_certificate_prefix:
  assumes "z^2 < 2*(2^i*10^999)^2 \<and> 2*(2^i*10^999)^2 < (z+1)^2"
    "int (height_mask_digits 999 (z mod 10^999)) = K"
  shows "int (height_prefix i 999) = K"
proof -
  have eq: "height_mask_digits 999 z = height_prefix i 999"
    using source_floor_mask[where n=999 and i=i] source_bracket_floor[OF assms(1)[THEN conjunct1] assms(1)[THEN conjunct2]]
    by (simp only: nat_int)
  show ?thesis using mask_truncate[OF eq] assms(2) by (simp only:)
qed

ML \<open>
val checked = @{thms decimal_floor_step source_floor_mask source_bracket_floor mask_certificate_prefix};
val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
        then () else error "Untrusted source stream transfer";
\<close>
end
