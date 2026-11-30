theory Double_Reverse_Dyadic_Readout
  imports Double_Reverse_Decimal_Source_Carry_Mask
begin

text \<open>The four-port one-birth law supplies each correction independently.
Four consecutive authenticated corrections erase the earlier residue at
eighteen bits. No period assumption is needed for erasure.\<close>

lemma double_reverse_dyadic_readout:
  fixes x :: "nat \<Rightarrow> int" and correction :: "nat \<Rightarrow> int"
  assumes step: "\<And>j. j < 4 \<Longrightarrow> x (Suc j) = 160 * x j + correction j"
  shows "x 4 mod 2^18 =
    (160^3 * correction 0 + 160^2 * correction 1 +
      160 * correction 2 + correction 3) mod 2^18"
proof -
  have b0: "(0::nat) < 4" and b1: "(1::nat) < 4"
    and b2: "(2::nat) < 4" and b3: "(3::nat) < 4" by simp_all
  have s0: "Suc 0 = 1" and s1: "Suc 1 = 2"
    and s2: "Suc 2 = 3" and s3: "Suc 3 = 4" by simp_all
  have one: "x 1 = 160 * x 0 + correction 0" using step[OF b0] by (simp only: s0)
  have two: "x 2 = 160 * x 1 + correction 1" using step[OF b1] by (simp only: s1)
  have three: "x 3 = 160 * x 2 + correction 2" using step[OF b2] by (simp only: s2)
  have four: "x 4 = 160 * x 3 + correction 3" using step[OF b3] by (simp only: s3)
  have eq: "x 4 = (160^4 * x 0) +
    (160^3 * correction 0 + 160^2 * correction 1 +
      160 * correction 2 + correction 3)"
    unfolding four three two one by (simp add: algebra_simps power_numeral)
  have divisible: "(160::int)^4 mod 2^18 = 0" by (simp add: power_numeral)
  have zero: "(160^4 * x 0) mod 2^18 = 0"
    using mod_mult_left_eq[of "160^4::int" "2^18" "x 0"] divisible by simp
  let ?tail = "160^3 * correction 0 + 160^2 * correction 1 +
    160 * correction 2 + correction 3"
  have "(160^4 * x 0 + ?tail) mod 2^18 =
    ((160^4 * x 0) mod 2^18 + ?tail) mod 2^18"
    by (rule mod_add_left_eq[symmetric])
  then show ?thesis using zero by (simp only: eq add_0)
qed

ML_file "double_reverse_dyadic_certificate.ML"

ML \<open>
  val checked = @{thms double_reverse_four_port_two_macro_defect_exact
    double_reverse_dyadic_readout};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "The double-reverse dyadic readout depends on an oracle";
\<close>

end
