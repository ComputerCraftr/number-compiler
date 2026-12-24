theory XOR_Reverse_Octal_Pi_Witness
  imports XOR_Reverse_Octal_Enclosed_Source.XOR_Reverse_Octal_Enclosed_Source
begin

text \<open>One bounded source prefix from the actual fixed-marker issuer at
120 + pi, start zero and count one. The two records below are finite observed
witnesses; no Python refinement or general Machin implementation theorem is
asserted. In particular the existing HOL issuer checker does not yet have a
pi source constructor, so its acceptance remains an explicit premise.\<close>

lemma octal_pi_arctan_bounds:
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
  note alternating = summable_Leibniz(2)[OF zero mono]
  note series = arctan_series[OF unit]
  show "(\<Sum>k<2*n. (-1)^k * (1 / real (k*2+1) * x^(k*2+1))) \<le> arctan x"
    using alternating pos series by auto
  show "arctan x \<le> (\<Sum>k<2*n+1. (-1)^k * (1 / real (k*2+1) * x^(k*2+1)))"
    using alternating pos series by auto
qed

lemma octal_pi_eight_place_bounds:
  "(314159265/100000000::real) \<le> pi"
  "pi < (314159266/100000000::real)"
proof -
  have five: "(0::real) < 1/5" "(1/5::real) \<le> 1" by norm_num+
  have other: "(0::real) < 1/239" "(1/239::real) \<le> 1" by norm_num+
  note a = octal_pi_arctan_bounds[OF five, of 4]
  note b = octal_pi_arctan_bounds[OF other, of 4]
  show "(314159265/100000000::real) \<le> pi"
    using machin a(1) b(2) by (norm_num [sum.lessThan_Suc] at *; linarith)
  show "pi < (314159266/100000000::real)"
    using machin a(2) b(1) by (norm_num [sum.lessThan_Suc] at *; linarith)
qed

lemma octal_pi_120_eight_place_floor:
  "floor ((8::real)^8 * (120 + pi)) = (2065973098::int)"
proof -
  note fact = octal_pi_offset_enclosure_floor[OF octal_pi_eight_place_bounds,
    where offset=120 and k=8 and r=2065973098]
  show ?thesis using fact by norm_num
qed

lemma octal_pi_120_positive: "(0::real) \<le> 120 + pi"
  using octal_pi_eight_place_bounds(1) by linarith

definition octal_pi_120_witness2 :: octal_issuer_witness where
  "octal_pi_120_witness2 =
    \<lparr>whole_lsd = [3,7,1], fraction_msd = [1,1,0,3,7,5,5,2],
      first_product_lsd = [2,6,7,2], lower_prefix_msd = [2],
      band_pairs = [(1,6)], returned_digits = [5], incoming_carry = 0\<rparr>"

definition octal_pi_120_witness3 :: octal_issuer_witness where
  "octal_pi_120_witness3 =
    \<lparr>whole_lsd = [3,7,1], fraction_msd = [1,1,0,3,7,5,5,2],
      first_product_lsd = [3,5,3,4], lower_prefix_msd = [4],
      band_pairs = [(0,2)], returned_digits = [7], incoming_carry = 1\<rparr>"

lemma octal_pi_120_witness_floor:
  assumes "w = octal_pi_120_witness2 \<or> w = octal_pi_120_witness3"
  shows "floor ((8::real)^(length (fraction_msd w)) * (120 + pi)) =
    int (octal_issuer_encoded w)"
  using octal_pi_120_eight_place_floor assms
  by (auto simp: octal_pi_120_witness2_def octal_pi_120_witness3_def
    octal_issuer_encoded_def octal_encode_def)

lemma octal_pi_120_witness_source:
  assumes captured: "w = octal_pi_120_witness2 \<or> w = octal_pi_120_witness3"
    and accepted: "octal_issuer_check source m start count w"
  shows "octal_issuer_source_digits w (120 + pi) (octal_integer_digit (120 + pi))"
  by (rule octal_issuer_source_digits_from_floor[OF accepted octal_pi_120_positive
      octal_pi_120_witness_floor[OF captured]])

lemma octal_pi_120_wrong_prefix:
  "floor ((8::real)^8 * (120 + pi)) \<noteq> (2065973099::int)"
  using octal_pi_120_eight_place_floor by simp

ML \<open>
  val checked = @{thms octal_pi_arctan_bounds octal_pi_eight_place_bounds
    octal_pi_120_eight_place_floor octal_pi_120_positive octal_pi_120_witness2_def
    octal_pi_120_witness3_def octal_pi_120_witness_floor octal_pi_120_witness_source
    octal_pi_120_wrong_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted pi witness bridge";
\<close>

end
