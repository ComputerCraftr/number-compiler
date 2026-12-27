theory XOR_Reverse_Octal_Pi_Witness
  imports XOR_Reverse_Octal_Enclosed_Source.XOR_Reverse_Octal_Enclosed_Source
begin

text \<open>The shared Machin issuer checks the scaled cell once. The two
captured records below exercise the distinct XOR carry and marker checks
at start zero and count one. They do not verify the executable producer.\<close>

lemma octal_pi_120_cell:
  "34661276924282184 = int 120 * int 281474976710656 + machin_integer_lower 281474976710656 9 3"
  "34661276924282360 = int 120 * int 281474976710656 + machin_integer_upper 281474976710656 9 3"
  "281474976710656 < atan_divisor 5 9"
  "281474976710656 < atan_divisor 239 3"
  "(34661276924282184::int) div int 16777216 = 34661276924282360 div int 16777216"
proof -
  have one: "(\<Sum>j<(1::nat). f j) = f 0" for f :: "nat \<Rightarrow> int"
    by (simp add: sum.lessThan_Suc)
  have step: "(\<Sum>j<numeral n. f j) =
      (\<Sum>j<pred_numeral n. f j) + f (pred_numeral n)" for n and f :: "nat \<Rightarrow> int"
    by (subst numeral_eq_Suc, rule sum.lessThan_Suc)
  show "34661276924282184 = int 120 * int 281474976710656 + machin_integer_lower 281474976710656 9 3"
    "34661276924282360 = int 120 * int 281474976710656 + machin_integer_upper 281474976710656 9 3"
    by (simp_all add: machin_integer_lower_def machin_integer_upper_def atan_integer_lower_def
      atan_integer_upper_def atan_signed_lower_def atan_signed_upper_def step one atan_ceiling_def
      atan_divisor_def)
  show "281474976710656 < atan_divisor 5 9" "281474976710656 < atan_divisor 239 3"
    by (simp_all add: atan_divisor_def)
  show "(34661276924282184::int) div int 16777216 = 34661276924282360 div int 16777216" by simp
qed

definition octal_pi_120_witness2 :: octal_issuer_witness where
  "octal_pi_120_witness2 =
    \<lparr>whole_lsd = [3,7,1], fraction_msd = [1,1,0,3,7,5,5,2],
      first_product_lsd = [2,6,7,2], lower_prefix_msd = [2],
      band_pairs = [(1,6)], returned_digits = [5], incoming_carry = 0\<rparr>"

definition octal_pi_120_witness3 :: octal_issuer_witness where
  "octal_pi_120_witness3 = octal_pi_120_witness2
    \<lparr>first_product_lsd := [3,5,3,4], lower_prefix_msd := [4],
      band_pairs := [(0,2)], returned_digits := [7], incoming_carry := 1\<rparr>"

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
    octal_product_digit_def octal_carry_step_def octal_issuer_upt_one list_all_iff Let_def)

lemmas octal_pi_120_checked = machin_octal_checked_source[
  where extra=8 and scale=281474976710656 and divisor=16777216 and offset=120
    and lower=34661276924282184 and upper=34661276924282360,
  OF _ _ octal_pi_120_cell(1,2) _ octal_pi_120_cell(3-5)]

lemma octal_pi_120_source:
  "octal_issuer_source_digits octal_pi_120_witness2 (120 + pi) (octal_integer_digit (120 + pi))"
  "octal_issuer_source_digits octal_pi_120_witness3 (120 + pi) (octal_integer_digit (120 + pi))"
proof -
  have eight: "Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0))))))) = (8::nat)" by presburger
  show "octal_issuer_source_digits octal_pi_120_witness2 (120 + pi) (octal_integer_digit (120 + pi))"
    "octal_issuer_source_digits octal_pi_120_witness3 (120 + pi) (octal_integer_digit (120 + pi))"
    using octal_pi_120_checked(1)[OF _ _ octal_pi_120_core(1)]
      octal_pi_120_checked(1)[OF _ _ octal_pi_120_core(2)]
    by (simp_all add: eight octal_pi_120_witness2_def octal_pi_120_witness3_def
      octal_issuer_encoded_def octal_encode_def)
qed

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
  have three: "Suc (Suc (Suc 0)) = (3::nat)" by presburger
  note binding2 = octal_issuer_checked_source_binding[OF octal_pi_120_core(1) octal_pi_120_source(1)]
  note binding3 = octal_issuer_checked_source_binding[OF octal_pi_120_core(2) octal_pi_120_source(2)]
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
    by (simp add: octal_pi_120_witness2_def octal_pi_120_witness3_def three)
qed

lemma octal_pi_120_eight_place_floor:
  "floor ((8::real)^8 * (120 + pi)) = (2065973098::int)"
  using machin_radix_equal_quotient_floor[where radix=8 and digits=8 and extra=8
    and divisor=16777216, OF _ _ octal_pi_120_cell(1,2) _ octal_pi_120_cell(3-5)]
  by simp

lemma octal_pi_120_reversed_marker:
  "floor ((8::real)^8 * (120 + pi)) \<noteq>
    int (octal_issuer_encoded (octal_pi_120_witness2\<lparr>whole_lsd := [1,7,3]\<rparr>))"
  using octal_pi_120_eight_place_floor
  by (simp add: octal_pi_120_witness2_def octal_issuer_encoded_def octal_encode_def)

lemma octal_pi_120_wrong_prefix:
  "floor ((8::real)^8 * (120 + pi)) \<noteq> (2065973099::int)"
  using octal_pi_120_eight_place_floor by simp

ML \<open>
  val checked = @{thms octal_pi_120_cell octal_pi_120_checked octal_pi_120_source octal_pi_120_eight_place_floor
    octal_pi_120_witness2_def octal_pi_120_witness3_def
    octal_pi_120_decode octal_pi_120_product octal_pi_120_core
    octal_pi_120_issued_band octal_pi_120_reversed_marker octal_pi_120_wrong_prefix};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted pi witness bridge";
\<close>

end
