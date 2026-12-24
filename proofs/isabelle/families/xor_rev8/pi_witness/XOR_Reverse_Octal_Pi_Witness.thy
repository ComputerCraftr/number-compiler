theory XOR_Reverse_Octal_Pi_Witness
  imports XOR_Reverse_Octal_Enclosed_Source.XOR_Reverse_Octal_Enclosed_Source
begin

text \<open>One bounded source prefix from the actual fixed-marker issuer at
120 + pi, start zero and count one. The two records below are finite observed
witnesses; no Python refinement or general Machin implementation theorem is
asserted. The finite issuer core is checked independently of the source;
the proved enclosure binds its source digits to pi itself.\<close>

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
  note alternating = summable_Leibniz(2)[OF zero mono, THEN mp, OF pos, THEN spec, of n]
  note series = arctan_series[OF unit]
  show "(\<Sum>k<2*n. (-1)^k * (1 / real (k*2+1) * x^(k*2+1))) \<le> arctan x"
    using alternating by (simp add: series)
  show "arctan x \<le> (\<Sum>k<2*n+1. (-1)^k * (1 / real (k*2+1) * x^(k*2+1)))"
    using alternating by (simp add: series)
qed

lemma octal_pi_eight_place_bounds:
  "(314159265/100000000::real) \<le> pi"
  "pi < (314159266/100000000::real)"
proof -
  have ident: "pi = 16 * arctan (1/5) - 4 * arctan (1/239)"
    using machin by simp
  show "(314159265/100000000::real) \<le> pi" "pi < (314159266/100000000::real)"
    unfolding ident
    using octal_pi_arctan_bounds[of "1/5" 4] octal_pi_arctan_bounds[of "1/239" 4]
    by (simp_all add: eval_nat_numeral)
qed

lemma octal_pi_120_eight_place_floor:
  "floor ((8::real)^8 * (120 + pi)) = (2065973098::int)"
proof -
  note fact = octal_pi_offset_enclosure_floor[OF octal_pi_eight_place_bounds,
    where offset=120 and k=8 and r=2065973098]
  show ?thesis using fact by simp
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
    and accepted: "octal_issuer_core m start count w"
  shows "octal_issuer_source_digits w (120 + pi) (octal_integer_digit (120 + pi))"
  by (rule octal_issuer_source_digits_from_floor[OF accepted octal_pi_120_positive
      octal_pi_120_witness_floor[OF captured]])

lemma octal_pi_120_decode:
  "octal_issuer_decode_check (octal_issuer_encoded octal_pi_120_witness2)
    (rev (fraction_msd octal_pi_120_witness2) @ whole_lsd octal_pi_120_witness2)"
  "octal_issuer_decode_check (octal_issuer_encoded octal_pi_120_witness3)
    (rev (fraction_msd octal_pi_120_witness3) @ whole_lsd octal_pi_120_witness3)"
  by (simp_all add: octal_pi_120_witness2_def octal_pi_120_witness3_def
    octal_issuer_encoded_def octal_encode_def)

lemma octal_pi_120_product:
  "octal_issuer_product_check 2 0
    (rev (whole_lsd octal_pi_120_witness2) @ fraction_msd octal_pi_120_witness2)
    (first_product_lsd octal_pi_120_witness2)"
  "octal_issuer_product_check 3 0
    (rev (whole_lsd octal_pi_120_witness3) @ fraction_msd octal_pi_120_witness3)
    (first_product_lsd octal_pi_120_witness3)"
  by (simp_all add: octal_pi_120_witness2_def octal_pi_120_witness3_def
    octal_product_digit_def octal_carry_step_def)

lemma octal_pi_120_core:
  "octal_issuer_core 2 0 1 octal_pi_120_witness2"
  "octal_issuer_core 3 0 1 octal_pi_120_witness3"
  using octal_pi_120_decode octal_pi_120_product
  by (simp_all add: octal_issuer_core_def octal_pi_120_witness2_def octal_pi_120_witness3_def
    octal_issuer_encoded_def octal_encode_def octal_issuer_reflected_def octal_issuer_first_def
    octal_product_digit_def octal_carry_step_def octal_issuer_upt_one list_all_iff Let_def
   )

lemma octal_pi_120_source:
  "octal_issuer_source_digits octal_pi_120_witness2 (120 + pi) (octal_integer_digit (120 + pi))"
  "octal_issuer_source_digits octal_pi_120_witness3 (120 + pi) (octal_integer_digit (120 + pi))"
  using octal_pi_120_witness_source octal_pi_120_core by blast+

lemma octal_pi_120_issued_band:
  "octal_checked_issued_band 2
      (octal_first_xor_sheet 2 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 2 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [2] [(1,6)] [5] = Some [5]"
  "octal_checked_issued_band 3
      (octal_first_xor_sheet 3 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 3 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [4] [(0,2)] [7] = Some [7]"
proof -
  note binding2 = octal_issuer_checked_source_binding[OF octal_pi_120_core(1) octal_pi_120_source(1)]
  note binding3 = octal_issuer_checked_source_binding[OF octal_pi_120_core(2) octal_pi_120_source(2)]
  have three: "Suc (Suc (Suc 0)) = (3::nat)" by presburger
  show "octal_checked_issued_band 2
      (octal_first_xor_sheet 2 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 2 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [2] [(1,6)] [5] = Some [5]"
    using octal_issuer_checked_band_transfer[OF octal_pi_120_core(1) binding2]
    by (simp add: octal_pi_120_witness2_def three)
  show "octal_checked_issued_band 3
      (octal_first_xor_sheet 3 3 (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))
      (octal_fixed_reflect 3 (octal_first_xor_sheet 3 3
        (octal_source_sheet (120 + pi) 3 (octal_integer_digit (120 + pi))))) 0 1 [4] [(0,2)] [7] = Some [7]"
    using octal_issuer_checked_band_transfer[OF octal_pi_120_core(2) binding3]
    by (simp add: octal_pi_120_witness3_def three)
qed

lemma octal_pi_120_reversed_marker:
  "floor ((8::real)^8 * (120 + pi)) \<noteq>
    int (octal_issuer_encoded (octal_pi_120_witness2\<lparr>whole_lsd := [1,7,3]\<rparr>))"
  using octal_pi_120_eight_place_floor
  by (simp add: octal_pi_120_witness2_def octal_issuer_encoded_def octal_encode_def)

lemma octal_pi_120_wrong_prefix:
  "floor ((8::real)^8 * (120 + pi)) \<noteq> (2065973099::int)"
  using octal_pi_120_eight_place_floor by simp

ML \<open>
  val checked = @{thms octal_pi_arctan_bounds octal_pi_eight_place_bounds
    octal_pi_120_eight_place_floor octal_pi_120_positive octal_pi_120_witness2_def
    octal_pi_120_witness3_def octal_pi_120_witness_floor octal_pi_120_witness_source
    octal_pi_120_decode octal_pi_120_product octal_pi_120_core octal_pi_120_source
    octal_pi_120_issued_band octal_pi_120_reversed_marker octal_pi_120_wrong_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted pi witness bridge";
\<close>

end
