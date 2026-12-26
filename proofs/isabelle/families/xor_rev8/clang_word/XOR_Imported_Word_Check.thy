theory XOR_Imported_Word_Check
  imports XOR_Imported_Word_Row
begin

unbundle bit_operations_syntax

text \<open>These checks address a guarded row and its ordered carry outlet.
The selected caller, word extent and executable refinement remain separate.\<close>

lemma clang_xor_one_row_guarded_word:
  assumes source: "source < 2^64" and reflected: "reflected < 2^64"
    and mode: "mode < 2^32" and inlet: "inlet < 2^32" and bits: "bits < 64"
    and multiply: "mode*reflected < 2^64" and product: "mode*reflected+inlet < 2^64"
    and outlet: "(mode*reflected+inlet) div 2^bits < 2^32"
  shows "clang_xor_word_digits source reflected mode inlet (2^bits-1) =
      take_bit bits (source XOR (mode*reflected+inlet))"
    and "clang_xor_word_outlet reflected mode inlet bits =
      (mode*reflected+inlet) div 2^bits"
proof -
  have mask: "(source XOR (mode*reflected+inlet)) AND (2^bits-1) =
      take_bit bits (source XOR (mode*reflected+inlet))"
    using take_bit_eq_mask[where n=bits and a="source XOR (mode*reflected+inlet)", symmetric]
    by (simp only: mask_eq_exp_minus_1)
  show "clang_xor_word_digits source reflected mode inlet (2^bits-1) =
      take_bit bits (source XOR (mode*reflected+inlet))"
    unfolding clang_xor_word_digits_def
    using multiply product mask by (simp only: mod_less)
  show "clang_xor_word_outlet reflected mode inlet bits =
      (mode*reflected+inlet) div 2^bits"
    unfolding clang_xor_word_outlet_def
    using multiply product outlet by (simp only: mod_less)
qed

lemma clang_xor_word_outlet_from_ordered_block:
  fixes source :: nat
  assumes source: "source < 2^64" and reflected: "reflected < 2^64"
    and mode: "mode < 2^32" and inlet: "inlet < 2^32" and bits: "bits < 64"
    and multiply: "mode*reflected < 2^64" and product: "mode*reflected+inlet < 2^64"
    and outlet: "(mode*reflected+inlet) div 2^bits < 2^32"
    and source_word: "reflected = xor_oct_value ds"
    and block: "xor_oct_mul_block mode ds inlet = (out, product_digits)"
    and word_bound: "xor_oct_value product_digits < 8^length ds"
    and width: "(2::nat)^bits = 8^length ds"
  shows "clang_xor_word_outlet reflected mode inlet bits = out"
proof -
  have exact: "mode*reflected+inlet = xor_oct_value product_digits + 8^length ds*out"
    using xor_oct_mul_exact[of mode ds inlet] source_word block by simp
  have divided: "(mode*reflected+inlet) div 2^bits = out"
    using word_bound by (simp add: exact width)
  show ?thesis using clang_xor_one_row_guarded_word(2)[OF source reflected mode inlet bits multiply product outlet]
    divided by simp
qed

lemma clang_xor_one_row_single_column:
  assumes source: "source < 8" and reflected: "reflected < 8"
    and mode: "mode = 2 \<or> mode = 3" and inlet: "inlet < mode"
  shows "clang_xor_word_digits source reflected mode inlet 7 =
      source XOR octal_product_digit mode reflected inlet"
    and "clang_xor_word_outlet reflected mode inlet 3 = octal_carry_step mode reflected inlet"
proof -
  let ?product = "mode*reflected+inlet"
  have product_small: "?product < 32" using mode reflected inlet by (cases "mode=2"; simp_all; linarith)
  have product64: "?product < 2^64" using product_small by arith
  have multiply64: "mode*reflected < 2^64" using mode reflected by (cases "mode=2"; simp_all; linarith)
  have outlet32: "?product div 8 < 2^32" using product_small by arith
  have masked: "(source XOR ?product) AND 7 = (source mod 8) XOR (?product mod 8)"
  proof -
    have mask: "(source XOR ?product) AND 7 = take_bit 3 (source XOR ?product)"
      using take_bit_eq_mask[where n=3 and a="source XOR ?product", symmetric] by (simp add: mask_eq_exp_minus_1)
    show ?thesis using mask take_bit_xor[where n=3 and a=source and b="?product"] by (simp add: take_bit_eq_mod)
  qed
  show "clang_xor_word_digits source reflected mode inlet 7 = source XOR octal_product_digit mode reflected inlet"
    unfolding clang_xor_word_digits_def octal_product_digit_def
    using source product64 multiply64 masked by (simp only: mod_less)
  show "clang_xor_word_outlet reflected mode inlet 3 = octal_carry_step mode reflected inlet"
    unfolding clang_xor_word_outlet_def octal_carry_step_def
    using product64 multiply64 outlet32 by (simp only: mod_less; simp add: mod_less)
qed

ML \<open>
  val checked = @{thms clang_xor_word_digits_def clang_xor_word_outlet_def
    clang_xor_one_row_guarded_word clang_xor_word_outlet_from_ordered_block
    clang_xor_one_row_single_column};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted imported XOR row";
\<close>
end
