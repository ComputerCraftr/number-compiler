theory Fermat_Joint_Character
  imports "HOL-Number_Theory.Quadratic_Reciprocity" "HOL-Number_Theory.Mod_Exp"
begin

text \<open>
A weighted character contradiction can be checked on its contracted
multiplicative identity. If the candidate is prime, the projection modulus
annihilates the root contribution and leaves exactly the quadratic character
of 9/5. The argument uses neither a discrete logarithm nor an exact order
of 3 or 5.
\<close>

lemma five_character_of_prime_two_mod_five:
  fixes p :: nat
  assumes prime: "prime p" and large: "5 < p"
    and mod_five: "p mod 5 = 2"
  shows "[(5::int) ^ ((p - 1) div 2) = -1] (mod int p)"
proof -
  have reduce: "int p mod 5 = 2"
    using arg_cong[OF mod_five, of int] by (simp only: of_nat_mod of_nat_numeral)
  have nonsquare: "\<not> QuadRes 5 (int p)"
  proof
    assume "QuadRes 5 (int p)"
    then obtain y where eq: "[y ^ 2 = int p] (mod 5)"
      unfolding QuadRes_def by blast
    have "(y mod 5)^2 mod 5 = 2"
      using eq reduce by (simp add: cong_def power_mod)
    moreover have "y mod 5 = 0 \<or> y mod 5 = 1 \<or> y mod 5 = 2 \<or>
      y mod 5 = 3 \<or> y mod 5 = 4" by presburger
    ultimately show False by auto
  qed
  have leg: "Legendre (int p) 5 = -1"
    using nonsquare reduce by (simp add: Legendre_def cong_def)
  have qr: "Legendre (int p) 5 * Legendre 5 (int p) = 1"
    using Quadratic_Reciprocity[OF prime, of 5] large by simp
  have "Legendre 5 (int p) = -1" using qr leg by simp
  moreover have p_gt: "2 < p" using large by simp
  have "[Legendre 5 (int p) = (5::int) ^ ((p - 1) div 2)] (mod int p)"
    by (rule euler_criterion[OF prime p_gt])
  ultimately show ?thesis by (simp only: cong_sym_eq)
qed

lemma nine_character_of_prime:
  fixes p :: nat
  assumes prime: "prime p" and large: "5 < p" and odd: "odd p"
  shows "[(9::int) ^ ((p - 1) div 2) = 1] (mod int p)"
proof -
  have square: "2 * ((p - 1) div 2) = p - 1" using odd by presburger
  have nonzero: "\<not> p dvd (3::nat)"
  proof
    assume "p dvd (3::nat)"
    then have "p \<le> 3" by (rule dvd_imp_le) simp
    with large show False by simp
  qed
  have power: "[(3::nat) ^ (p - 1) = 1] (mod p)"
    by (rule fermat_theorem[OF prime nonzero])
  have lifted: "[int ((3::nat) ^ (p - 1)) = int (1::nat)] (mod int p)"
    by (rule iffD2[OF cong_int_iff power])
  have "(9::int) ^ ((p - 1) div 2) = (3::int) ^ (p - 1)"
    using power_mult[of "3::int" 2 "((p - 1) div 2)"] square by simp
  then show ?thesis using lifted by simp
qed

theorem projected_character_contradicts_prime:
  fixes p e d r :: nat and u c :: int
  assumes large: "5 < p" and odd: "odd p" and five: "p mod 5 = 2"
    and nonzero: "0 < u" "u < int p"
    and exponent: "d * e = p - 1" "r * e = (p - 1) div 2"
    and rotation: "[c ^ e = 1] (mod int p)"
    and relation: "[u ^ d * 5 ^ r = c * 9 ^ r] (mod int p)"
  shows "\<not> prime p"
proof
  assume prime: "prime p"
  have nat_u: "int (nat u) = u" using nonzero by simp
  have "\<not> p dvd nat u"
  proof
    assume div: "p dvd nat u"
    have pos: "0 < nat u" using nonzero(1) by simp
    have "p \<le> nat u" by (rule dvd_imp_le[OF div pos])
    then have "int p \<le> int (nat u)" by (rule of_nat_mono)
    with nat_u nonzero(2) show False by simp
  qed
  then have "[(nat u) ^ (p - 1) = 1] (mod p)"
    by (rule fermat_theorem[OF prime])
  then have left_unit: "[u ^ (p - 1) = 1] (mod int p)"
    using nat_u by (simp only: cong_int_iff[symmetric] of_nat_power of_nat_1)
  have left: "[u ^ (p - 1) * 5 ^ ((p - 1) div 2) = -1] (mod int p)"
    using cong_mult[OF left_unit five_character_of_prime_two_mod_five[OF prime large five]]
    by simp
  have right: "[c ^ e * 9 ^ ((p - 1) div 2) = 1] (mod int p)"
    using cong_mult[OF rotation nine_character_of_prime[OF prime large odd]]
    by simp
  have join: "[u ^ (p - 1) * 5 ^ ((p - 1) div 2) =
    c ^ e * 9 ^ ((p - 1) div 2)] (mod int p)"
    using cong_pow[OF relation, of e]
    by (simp only: power_mult_distrib power_mult[symmetric] exponent)
  have impossible: "[(-1::int) = 1] (mod int p)"
    using left join right by (meson cong_sym cong_trans)
  then have "int p dvd int (2::nat)" by (simp add: cong_iff_dvd_diff)
  then have "p dvd (2::nat)" by (rule iffD1[OF int_dvd_int_iff])
  then have "p \<le> 2" by (rule dvd_imp_le) simp
  with large show False by simp
qed

lemma fermat_four_joint_anchor:
  "(5 * 39324::nat) mod 65537 = 9"
  "[(39324::nat)^2048 = 8192] (mod 65537)"
  "(13 * 2^3::nat) mod 32 = 8"
  "(2::nat)^13 = 8192"
  "(2::nat)^16 mod 65537 = 65536"
proof -
  show "[(39324::nat)^2048 = 8192] (mod 65537)"
    by (simp only: cong_power_nat_code) simp
  show "(5 * 39324::nat) mod 65537 = 9" by simp
  show "(13 * 2^3::nat) mod 32 = 8" by simp
  show "(2::nat)^13 = 8192" by simp
  show "(2::nat)^16 mod 65537 = 65536" by simp
qed

lemma fermat_five_projected_character:
  "[(2751978975::int) ^ 256 * 5 ^ 128 = 9 ^ 128] (mod 4294967297)"
proof -
  have root: "[(2751978975::int)^256 = 3376886604] (mod 4294967297)"
    by (simp only: cong_power_int_code) simp
  have den: "[(5::int)^128 = 635070751] (mod 4294967297)"
    by (simp only: cong_power_int_code) simp
  have num: "[(9::int)^128 = 547249794] (mod 4294967297)"
    by (simp only: cong_power_int_code) simp
  have product: "[(3376886604::int) * 635070751 = 547249794] (mod 4294967297)"
    by (simp add: cong_def)
  have left: "[(2751978975::int)^256 * 5^128 = 547249794] (mod 4294967297)"
    by (rule cong_trans[OF cong_mult[OF root den] product])
  show ?thesis by (rule cong_trans[OF left cong_sym[OF num]])
qed

lemma fermat_six_projected_character:
  "[(12172053738219118948::int) ^ 512 * 5 ^ 256 = 9 ^ 256]
      (mod 18446744073709551617)"
proof -
  have root: "[(12172053738219118948::int)^512 = 16824119271073255994]
      (mod 18446744073709551617)"
    by (simp only: cong_power_int_code) simp
  have den: "[(5::int)^256 = 6009576356606889294] (mod 18446744073709551617)"
    by (simp only: cong_power_int_code) simp
  have num: "[(9::int)^256 = 13776803080961379740] (mod 18446744073709551617)"
    by (simp only: cong_power_int_code) simp
  have product: "[(16824119271073255994::int) * 6009576356606889294 = 13776803080961379740]
      (mod 18446744073709551617)" by (simp add: cong_def)
  have left: "[(12172053738219118948::int)^512 * 5^256 = 13776803080961379740]
      (mod 18446744073709551617)"
    by (rule cong_trans[OF cong_mult[OF root den] product])
  show ?thesis by (rule cong_trans[OF left cong_sym[OF num]])
qed

theorem fermat_six_joint_character_composite:
  "\<not> prime (18446744073709551617::nat)"
proof -
  have relation: "[(12172053738219118948::int)^512 * 5^256 = 1 * 9^256]
    (mod int (18446744073709551617::nat))"
    using fermat_six_projected_character by (simp only: mult_1 of_nat_numeral)
  show ?thesis
    by (rule projected_character_contradicts_prime[where p=18446744073709551617
    and u=12172053738219118948
    and d=512 and e=36028797018963968 and r=256 and c=1,
    OF _ _ _ _ _ _ _ _ relation]) simp_all
qed

theorem fermat_five_joint_character_composite:
  "\<not> prime (4294967297::nat)"
proof -
  have relation: "[(2751978975::int)^256 * 5^128 = 1 * 9^128]
    (mod int (4294967297::nat))"
    using fermat_five_projected_character by (simp only: mult_1 of_nat_numeral)
  show ?thesis
    by (rule projected_character_contradicts_prime[where p=4294967297 and u=2751978975
    and d=256 and e=16777216 and r=128 and c=1,
    OF _ _ _ _ _ _ _ _ relation]) simp_all
qed

ML \<open>
  val checked = @{thms projected_character_contradicts_prime fermat_four_joint_anchor
    fermat_five_joint_character_composite fermat_six_joint_character_composite};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Fermat joint character depends on an oracle";
\<close>

end
