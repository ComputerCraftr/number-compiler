theory XOR_Reverse_Octal_Pi_Floor
  imports XOR_Reverse_Octal_Enclosed_Source
begin

corollary machin_octal_checked_source:
  fixes offset extra n5 n239 scale divisor :: nat and lower upper :: int
  assumes scale_eq: "scale = 8^(length (fraction_msd w)+extra)" and divisor_eq: "divisor = 8^extra"
    and lower_eq: "lower = int offset * int scale + machin_integer_lower scale n5 n239"
    and upper_eq: "upper = int offset * int scale + machin_integer_upper scale n5 n239"
    and core: "octal_issuer_core m start count w"
    and stop5: "scale < atan_divisor 5 n5" and stop239: "scale < atan_divisor 239 n239"
    and equal: "lower div int divisor = upper div int divisor"
    and encoded: "lower div int divisor = int (octal_issuer_encoded w)"
  shows "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    and "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) div
      int (8^(length (fraction_msd w))) = int (octal_encode (rev (whole_lsd w)))"
    and "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) mod
      int (8^(length (fraction_msd w))) = int (horner_sum id 8 (rev (fraction_msd w)))"
proof -
  have radix: "1 < (8::nat)" by simp
  have word_valid: "\<forall>d\<in>set (fraction_msd w). d < 8"
    using core by (auto simp: octal_issuer_core_def list_all_iff Let_def)
  have split: "lower div int divisor =
      int (octal_encode (rev (whole_lsd w))) * int (8^(length (fraction_msd w))) +
      int (horner_sum id 8 (rev (fraction_msd w)))"
    using encoded octal_issuer_encoded_fraction_split[of w] by simp
  have width: "length (fraction_msd w) = length (fraction_msd w)" by (rule refl)
  note source = machin_radix_checked_horner_readout[
    OF scale_eq divisor_eq lower_eq upper_eq radix stop5 stop239 equal width word_valid split]
  have floor: "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) =
      int (octal_issuer_encoded w)"
    using source(1) encoded by simp
  have nonneg: "0 \<le> real offset + pi" using pi_gt_zero by simp
  have digits: "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    by (rule octal_issuer_source_digits_from_floor[OF core nonneg floor])
  show "octal_issuer_source_digits w (real offset + pi) (octal_integer_digit (real offset + pi))"
    by (rule digits)
  show "octal_canonical_width (nat (floor (real offset + pi))) (length (whole_lsd w))"
    by (rule octal_issuer_integer_width_from_floor[OF core nonneg floor])
  show "octal_checked_issued_band m
      (octal_first_xor_sheet m (length (whole_lsd w))
        (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi))))
      (octal_fixed_reflect (length (whole_lsd w))
        (octal_first_xor_sheet m (length (whole_lsd w))
          (octal_source_sheet (real offset + pi) (length (whole_lsd w)) (octal_integer_digit (real offset + pi)))))
      start count (lower_prefix_msd w) (band_pairs w) (returned_digits w) = Some (returned_digits w)"
    by (rule octal_issuer_checked_band_transfer[OF core octal_issuer_checked_source_binding[OF core digits]])
  show "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) div
      int (8^(length (fraction_msd w))) = int (octal_encode (rev (whole_lsd w)))"
    using source(2) by simp
  show "floor ((8::real)^(length (fraction_msd w)) * (real offset + pi)) mod
      int (8^(length (fraction_msd w))) = int (horner_sum id 8 (rev (fraction_msd w)))"
    using source(3) by simp
qed

ML \<open>
  val checked = @{thms machin_octal_checked_source};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Machin octal issuer bridge";
\<close>

end
