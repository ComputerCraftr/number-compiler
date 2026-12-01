theory Mersenne_Eleven_Character
  imports "HOL-Number_Theory.Quadratic_Reciprocity" "HOL-Number_Theory.Mod_Exp"
begin

text \<open>The actual carrier is the quadratic ring modulo 2047 with
square root of three. Primality is a hypothesis only in the Frobenius
and norm-character arguments.\<close>

definition m11_eq :: "int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> bool" where
  "m11_eq a b \<longleftrightarrow> [fst a = fst b] (mod 2047) \<and> [snd a = snd b] (mod 2047)"

lemma m11_eq_equiv: "equivp m11_eq"
  by (rule equivpI) (auto simp add: reflp_def symp_def transp_def m11_eq_def
    intro: cong_sym cong_trans)

quotient_type m11_quad = "int \<times> int" / m11_eq by (rule m11_eq_equiv)

instantiation m11_quad :: comm_ring_1
begin

lift_definition zero_m11_quad :: m11_quad is "(0,0)" .
lift_definition one_m11_quad :: m11_quad is "(1,0)" .
lift_definition plus_m11_quad :: "m11_quad \<Rightarrow> m11_quad \<Rightarrow> m11_quad"
  is "\<lambda>(a,b) (c,d). (a+c, b+d)"
  by (auto simp add: m11_eq_def case_prod_unfold intro: cong_add)
lift_definition minus_m11_quad :: "m11_quad \<Rightarrow> m11_quad \<Rightarrow> m11_quad"
  is "\<lambda>(a,b) (c,d). (a-c, b-d)"
  by (auto simp add: m11_eq_def case_prod_unfold intro: cong_diff)
lift_definition uminus_m11_quad :: "m11_quad \<Rightarrow> m11_quad"
  is "\<lambda>(a,b). (-a, -b)"
  by (auto simp add: m11_eq_def case_prod_unfold intro: cong_uminus)
lift_definition times_m11_quad :: "m11_quad \<Rightarrow> m11_quad \<Rightarrow> m11_quad"
  is "\<lambda>(a,b) (c,d). (a*c+3*b*d, a*d+b*c)"
  by (auto simp add: m11_eq_def case_prod_unfold
      intro: cong_add cong_mult cong_scalar_left)

instance
  by standard (transfer; simp add: case_prod_unfold m11_eq_def algebra_simps cong_def)+
end

lift_definition m11_pair :: "int \<Rightarrow> int \<Rightarrow> m11_quad" is Pair .

lemma m11_pair_eq:
  "(m11_pair a b = m11_pair c d) \<longleftrightarrow>
   [a = c] (mod 2047) \<and> [b = d] (mod 2047)"
  by transfer (simp add: m11_eq_def)
lemma m11_pair_zero [simp]: "m11_pair 0 0 = 0" by transfer (simp add: m11_eq_def)
lemma m11_pair_one [simp]: "m11_pair 1 0 = 1" by transfer (simp add: m11_eq_def)
lemma m11_pair_add:
  "m11_pair a b + m11_pair c d = m11_pair (a+c) (b+d)"
  by transfer (simp add: m11_eq_def)
lemma m11_pair_mul:
  "m11_pair a b * m11_pair c d = m11_pair (a*c+3*b*d) (a*d+b*c)"
  by transfer (simp add: m11_eq_def)
lemma m11_pair_neg:
  "- m11_pair a b = m11_pair (-a) (-b)"
  by transfer (simp add: m11_eq_def)
lemma m11_nat:
  "of_nat n = m11_pair (int n) 0"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have "of_nat (Suc n) = m11_pair 1 0 + m11_pair (int n) 0"
    by (simp only: of_nat_Suc Suc.IH m11_pair_one)
  then show ?case by (simp only: m11_pair_add of_nat_Suc of_nat_1 add_0_right)
qed
lemma m11_scalar_zero:
  "m11_pair (int n) 0 = 0 \<longleftrightarrow> 2047 dvd n"
proof -
  have "(m11_pair (int n) 0 = m11_pair 0 0) \<longleftrightarrow> int (2047::nat) dvd int n"
    by (simp only: m11_pair_eq of_nat_numeral cong_0_iff dvd_0_right simp_thms)
  then show ?thesis by (simp only: m11_pair_zero int_dvd_int_iff)
qed
lemma m11_char: "CHAR(m11_quad) = 2047"
  by (rule CHAR_eqI) (simp_all only: m11_nat m11_scalar_zero dvd_refl)

abbreviation m11_scalar :: "int \<Rightarrow> m11_quad" where
  "m11_scalar a \<equiv> m11_pair a 0"

lemma m11_scalar_power:
  "m11_scalar a ^ n = m11_scalar (a ^ n)"
  by (induction n) (simp_all add: m11_pair_mul)

lemma m11_three_nonsquare:
  assumes prime: "prime (2047::nat)"
  shows "[(3::int)^1023 = -1] (mod 2047)"
proof -
  have residue: "QuadRes 3 (2047::int)"
    unfolding QuadRes_def by (rule exI[of _ 1]) (simp add: cong_def)
  then have leg: "Legendre 2047 3 = 1" by (simp add: Legendre_def cong_def)
  have reciprocity: "Legendre 2047 3 * Legendre 3 2047 = -1"
    using Quadratic_Reciprocity[OF prime, of 3] by simp
  have "Legendre 3 2047 = -1" using reciprocity leg by simp
  moreover have "[Legendre 3 (int (2047::nat)) = (3::int)^((2047-1) div 2)]
    (mod int (2047::nat))"
    by (rule euler_criterion[OF prime]) simp
  moreover have "(2047-1) div 2 = (1023::nat)" by simp
  ultimately show ?thesis by (simp only: of_nat_numeral cong_sym_eq)
qed

lemma m11_scalar_frobenius:
  assumes prime: "prime (2047::nat)"
  shows "m11_scalar (int a) ^ 2047 = m11_scalar (int a)"
proof (cases "(2047::nat) dvd a")
  case True
  then have zero: "m11_scalar (int a) = 0"
    by (simp only: m11_scalar_zero)
  then show ?thesis by simp
next
  case False
  have exp: "[(a::nat)^(2047-1) = 1] (mod 2047)"
    by (rule fermat_theorem[OF prime False])
  have pred: "(2047-1) = (2046::nat)" by simp
  have scalar: "[a^2046 * a = a] (mod 2047)"
    using cong_scalar_right[OF exp, of a] by (simp only: pred mult_1)
  have count: "(2047::nat) = 2046 + 1" by simp
  have "[a^2047 = a] (mod 2047)"
    by (subst count) (simp only: power_add power_one_right scalar)
  then have lift: "[int (a^2047) = int a] (mod int (2047::nat))"
    by (rule iffD2[OF cong_int_iff])
  then show ?thesis by (simp only: m11_scalar_power m11_pair_eq of_nat_power of_nat_numeral cong_refl)
qed

lemma m11_frobenius:
  assumes prime: "prime (2047::nat)"
  shows "m11_pair (int a) (int b) ^ 2047 = m11_pair (int a) (- int b)"
proof -
  let ?u = "m11_pair 0 1"
  have layout: "m11_pair (int a) (int b) = m11_scalar (int a) + m11_scalar (int b) * ?u"
    by (simp add: m11_pair_mul m11_pair_add)
  have char_prime: "prime CHAR(m11_quad)" using prime by (simp only: m11_char)
  have char: "2047 = CHAR(m11_quad)" by (simp only: m11_char)
  have split: "m11_pair (int a) (int b) ^ 2047 =
     m11_scalar (int a) ^ 2047 + m11_scalar (int b) ^ 2047 * ?u ^ 2047"
    using arg_cong[OF layout, of "\<lambda>x. x ^ 2047"]
      freshmans_dream[where x="m11_scalar (int a)" and y="m11_scalar (int b) * ?u",
        OF char_prime char]
    by (simp only: power_mult_distrib)
  have square: "?u^2 = m11_scalar 3" by (simp add: power2_eq_square m11_pair_mul)
  have parity: "m11_scalar 3 ^ 1023 = m11_scalar (-1)"
    unfolding m11_scalar_power using m11_three_nonsquare[OF prime]
    by (simp only: m11_pair_eq cong_refl simp_thms)
  have count: "(2047::nat) = 2 * 1023 + 1" by simp
  have "?u^2047 = (?u^2)^1023 * ?u"
    by (subst count) (simp only: power_add power_mult power_one_right)
  also have "... = m11_scalar (-1) * ?u" by (simp only: square parity)
  also have "... = - ?u" by (simp add: m11_pair_neg m11_pair_mul)
  finally have root: "?u^2047 = - ?u" .
  show ?thesis unfolding split root m11_scalar_frobenius[OF prime]
    by (simp add: m11_pair_neg m11_pair_mul m11_pair_add)
qed

lemma m11_norm_half:
  fixes a b :: nat
  fixes g inverse sign :: m11_quad
  defines "n \<equiv> m11_scalar (int a^2 - 3 * int b^2)"
  assumes prime: "prime (2047::nat)"
  assumes unit: "n * inverse = 1"
    and relation: "g * n = m11_pair (int a) (int b) ^ 2"
    and norm_character: "n ^ 1023 = sign"
    and cancel: "sign * sign = 1"
  shows "g ^ 1024 = sign"
proof -
  let ?z = "m11_pair (int a) (int b)"
  have count: "(2048::nat) = 2047 + 1" by simp
  have "?z ^ 2048 = ?z ^ 2047 * ?z"
    by (subst count) (simp only: power_add power_one_right)
  also have "... = n" unfolding m11_frobenius[OF prime] n_def
    by (simp add: m11_pair_mul power2_eq_square algebra_simps)
  finally have ordered: "?z ^ 2048 = n" .
  have raised: "g ^ 1024 * n ^ 1024 = n"
    using arg_cong[OF relation, of "\<lambda>x. x ^ 1024"] ordered
    by (simp only: power_mult_distrib power_mult[symmetric]) simp
  have successor: "(1024::nat) = 1 + 1023" by simp
  have raised_norm: "n ^ 1024 = n * sign"
    by (subst successor) (simp only: power_add power_one_right norm_character)
  have "g ^ 1024 * sign = (g ^ 1024 * sign) * (n * inverse)"
    by (simp only: unit mult_1_right)
  also have "... = (g ^ 1024 * n ^ 1024) * inverse"
    by (simp only: raised_norm mult_ac)
  also have "... = 1" by (simp only: raised unit)
  finally have signed: "g ^ 1024 * sign = 1" .
  have "g ^ 1024 = (g ^ 1024 * sign) * sign"
    by (simp only: mult.assoc cancel mult_1_right)
  also have "... = sign" by (simp only: signed mult_1_left)
  finally show ?thesis .
qed

lemma m11_norm_of_parity_product:
  assumes prime: "prime (2047::nat)"
  shows "m11_scalar 8662 ^ 1023 = 1"
proof -
  have auxiliary: "prime (79::nat)" by simp
  have square: "QuadRes 79 (2047::int)"
    unfolding QuadRes_def by (rule exI[of _ 25]) (simp add: cong_def)
  then have aux_character: "Legendre 2047 79 = 1" by (simp add: Legendre_def cong_def)
  have reciprocity: "Legendre (int (2047::nat)) (int (79::nat)) *
        Legendre (int (79::nat)) (int (2047::nat)) =
        (-1::int)^((2047-1) div 2 * ((79-1) div 2))"
    by (rule Quadratic_Reciprocity[OF prime _ auxiliary]) simp_all
  have leg: "Legendre 79 2047 = -1" using reciprocity by (simp add: aux_character)
  have euler: "[Legendre 79 (int (2047::nat)) = (79::int)^((2047-1) div 2)]
    (mod int (2047::nat))" by (rule euler_criterion[OF prime]) simp
  have half: "(2047-1) div 2 = (1023::nat)" by simp
  have "[(79::int)^1023 = -1] (mod 2047)"
    using cong_sym[OF euler] by (simp only: of_nat_numeral half leg)
  then have seventy_nine: "m11_scalar 79 ^ 1023 = m11_scalar (-1)"
    by (simp only: m11_scalar_power m11_pair_eq cong_refl simp_thms)
  have three: "m11_scalar 3 ^ 1023 = m11_scalar (-1)"
    using m11_three_nonsquare[OF prime]
    by (simp only: m11_scalar_power m11_pair_eq cong_refl simp_thms)
  have "[(2::int)^1023 = 1] (mod 2047)" by (simp only: cong_power_int_code) simp
  then have two: "m11_scalar 2 ^ 1023 = 1"
    by (simp only: m11_scalar_power m11_pair_one[symmetric] m11_pair_eq cong_refl simp_thms)
  have product: "m11_scalar 8662 = m11_scalar 2 * m11_scalar 3 * m11_scalar 79"
    by (simp add: m11_pair_mul m11_pair_eq cong_def)
  show ?thesis
    unfolding product power_mult_distrib two three seventy_nine
    by (simp add: m11_pair_mul)
qed

lemma m11_norm_of_source:
  "m11_scalar (-2) ^ 1023 = m11_scalar (-1)"
proof -
  have projection: "[(2045::int)^1023 = -1] (mod 2047)"
    by (simp only: cong_power_int_code) simp
  have "[-2 = (2045::int)] (mod 2047)" by (simp add: cong_def)
  then have "[( -2 :: int)^1023 = (2045::int)^1023] (mod 2047)" by (rule cong_pow)
  then have "[( -2 :: int)^1023 = -1] (mod 2047)" by (rule cong_trans[OF _ projection])
  then show ?thesis by (simp only: m11_scalar_power m11_pair_eq cong_refl simp_thms)
qed

theorem m11_joint_character_composite:
  "\<not> prime (2047::nat)"
proof
  assume prime: "prime (2047::nat)"
  let ?origin = "m11_pair 2045 2046"
  let ?paired = "m11_pair 340 335"
  let ?root = "m11_pair 853 277"
  have invert_origin: "m11_scalar (-2) * m11_scalar 1023 = 1"
    by (simp only: m11_pair_mul m11_pair_one[symmetric] m11_pair_eq) (simp add: cong_def)
  have origin_relation: "?origin * m11_scalar (-2) = m11_pair 1 1 ^ 2"
    by (simp add: power2_eq_square m11_pair_mul m11_pair_eq cong_def)
  have sign_square: "m11_scalar (-1) * m11_scalar (-1) = 1" by (simp add: m11_pair_mul)
  have origin_half: "?origin^1024 = m11_scalar (-1)"
  proof -
    have exact: "(1::int)^2 - 3*1^2 = -2" by simp
    show ?thesis
      by (rule m11_norm_half[OF prime, where a=1 and b=1 and inverse="m11_scalar 1023"])
        (simp_all only: of_nat_1 exact invert_origin origin_relation m11_norm_of_source sign_square)
  qed
  have invert_pair: "m11_scalar 8662 * m11_scalar 488 = 1"
    by (simp only: m11_pair_mul m11_pair_one[symmetric] m11_pair_eq) (simp add: cong_def)
  have pair_relation: "?paired * m11_scalar 8662 = m11_pair 337 187 ^ 2"
    by (simp add: power2_eq_square m11_pair_mul m11_pair_eq cong_def)
  have pair_half: "?paired^1024 = 1"
  proof -
    have exact: "(337::int)^2 - 3*(187::int)^2 = 8662" by simp
    show ?thesis
      by (rule m11_norm_half[OF prime, where a=337 and b=187 and inverse="m11_scalar 488"])
        (simp_all only: exact of_nat_numeral invert_pair pair_relation m11_norm_of_parity_product[OF prime] mult_1_right)
  qed
  have relation: "?root^4 = ?origin^2 * ?paired^6"
    by (simp add: power2_eq_square power_numeral_even power_numeral_odd
      m11_pair_mul m11_pair_eq cong_def)
  have clock: "(4::nat)*512 = 2048" "(2::nat)*512 = 1024" "(6::nat)*512 = 3072"
    by simp_all
  have cube_clock: "(3072::nat) = 1024*3" by simp
  have square_side: "?paired ^ 3072 = 1"
    by (subst cube_clock) (simp only: power_mult pair_half power_one)
  have target: "?root^2048 = m11_scalar (-1)"
    using arg_cong[OF relation, of "\<lambda>x. x^512"]
    by (simp only: power_mult_distrib power_mult[symmetric] clock
      origin_half square_side mult_1_right)
  have "?root ^ 2048 = m11_pair 853 (-277) * ?root"
  proof -
    have successor: "(2048::nat) = 2047 + 1" by simp
    show ?thesis
      by (subst successor) (simp only: power_add power_one_right
        m11_frobenius[OF prime, of 853 277, simplified of_nat_numeral])
  qed
  also have "... = 1"
    by (simp only: m11_pair_mul m11_pair_one[symmetric] m11_pair_eq) (simp add: cong_def)
  finally have "m11_scalar (-1) = 1" using target by simp
  then show False
    by (simp only: m11_pair_one[symmetric] m11_pair_eq) (simp add: cong_def)
qed

lemma supplied_band_column:
  fixes coefficient inlet :: int
  shows "coefficient + inlet = (coefficient + inlet) mod 2 +
     2 * ((coefficient + inlet) div 2)"
  by presburger

lemma supplied_band_minus_one:
  fixes coefficient inlet :: int
  assumes "odd (coefficient + inlet)"
  shows "coefficient + inlet = -1 + 2 * ((coefficient + inlet + 1) div 2)"
  using assms by presburger

ML \<open>
  val checked = @{thms m11_frobenius m11_norm_half m11_joint_character_composite
    supplied_band_column supplied_band_minus_one};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "M11 character proof depends on an oracle";
\<close>

end
