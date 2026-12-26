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

text \<open>The selected entry accepts widths 1--20 and modes 2 and 3.  The
source and reflected premises express its admitted mask extent; identifying
them with the C++ guard and Python conversion is a separate refinement.\<close>
lemma clang_xor_selected_guarded:
  fixes source reflected width mode inlet :: nat
  assumes width: "1 \<le> width" "width \<le> 20"
    and mode: "mode = 2 \<or> mode = 3" and inlet: "inlet < mode"
    and source: "source < 2^(3*width)" and reflected: "reflected < 2^(3*width)"
  shows "clang_xor_word_digits source reflected mode inlet (2^(3*width)-1) =
      take_bit (3*width) (source XOR (mode*reflected+inlet))"
    and "clang_xor_word_outlet reflected mode inlet (3*width) =
      (mode*reflected+inlet) div 2^(3*width)"
proof -
  have exponent: "3*width \<le> 60" using width by linarith
  have scale: "(2::nat)^(3*width) \<le> 2^60"
    by (rule power_increasing[OF exponent]) simp
  have maxword: "(2::nat)^60 \<le> 2^64" by simp
  have source64: "source < 2^64"
    by (rule less_le_trans[OF source le_trans[OF scale maxword]])
  have reflected64: "reflected < 2^64"
    by (rule less_le_trans[OF reflected le_trans[OF scale maxword]])
  have mode32: "mode < 2^32" using mode by auto
  have inlet32: "inlet < 2^32" by (rule less_trans[OF inlet mode32])
  have bits: "3*width < 64" using exponent by linarith
  have bounded: "mode*reflected+inlet < mode*2^(3*width)"
  proof -
    have "mode*reflected+inlet < mode*Suc reflected" using inlet by simp
    also have "... \<le> mode*2^(3*width)"
      by (rule mult_le_mono2) (use reflected in simp)
    finally show ?thesis .
  qed
  have product64: "mode*reflected+inlet < 2^64"
  proof -
    have "mode*2^(3*width) \<le> 3*2^60"
      by (rule mult_le_mono[OF _ scale]) (use mode in auto)
    also have "... \<le> 2^64" by simp
    finally show ?thesis by (rule less_le_trans[OF bounded])
  qed
  have multiply64: "mode*reflected < 2^64"
    by (rule le_less_trans[OF le_add1 product64])
  have outlet32: "(mode*reflected+inlet) div 2^(3*width) < 2^32"
  proof -
    have "(mode*reflected+inlet) div 2^(3*width) < mode"
      using bounded by (simp add: div_less_iff_less_mult)
    then show ?thesis using mode32 by linarith
  qed
  show "clang_xor_word_digits source reflected mode inlet (2^(3*width)-1) =
      take_bit (3*width) (source XOR (mode*reflected+inlet))"
    "clang_xor_word_outlet reflected mode inlet (3*width) =
      (mode*reflected+inlet) div 2^(3*width)"
    using clang_xor_one_row_guarded_word[OF source64 reflected64 mode32 inlet32 bits
      multiply64 product64 outlet32] .
qed

text \<open>Nonnegative signed source values can be converted to natural words
without truncation. The CPython conversion and geometry branch still require
a source-level binding.\<close>
lemma clang_xor_selected_signed_source:
  fixes source reflected :: int and width mode inlet :: nat
  assumes nonnegative: "0 \<le> source" "0 \<le> reflected"
    and extent: "source < int (2^(3*width))" "reflected < int (2^(3*width))"
    and width: "1 \<le> width" "width \<le> 20"
    and mode: "mode = 2 \<or> mode = 3" and inlet: "inlet < mode"
  shows "int (nat source) = source \<and> int (nat reflected) = reflected"
    and "clang_xor_word_outlet (nat reflected) mode inlet (3*width) =
      (mode * nat reflected + inlet) div 2^(3*width)"
proof -
  have source: "nat source < 2^(3*width)"
    using extent(1) nat_less_iff[OF nonnegative(1)] by simp
  have reflected: "nat reflected < 2^(3*width)"
    using extent(2) nat_less_iff[OF nonnegative(2)] by simp
  show "int (nat source) = source \<and> int (nat reflected) = reflected"
    using nonnegative by simp
  show "clang_xor_word_outlet (nat reflected) mode inlet (3*width) =
      (mode * nat reflected + inlet) div 2^(3*width)"
    by (rule clang_xor_selected_guarded(2)[OF width mode inlet source reflected])
qed

lemma xor_oct_ordered_block_division:
  assumes source: "reflected = xor_oct_value ds"
    and block: "xor_oct_mul_block mode ds inlet = (out, product_digits)"
    and bound: "xor_oct_value product_digits < 8^length ds"
    and scale: "(2::nat)^bits = 8^length ds"
  shows "(mode*reflected+inlet) div 2^bits = out"
proof -
  have exact: "mode*reflected+inlet = xor_oct_value product_digits + 8^length ds*out"
    using xor_oct_mul_exact[where m=mode and ds=ds and c=inlet] source block by simp
  show ?thesis using bound by (simp add: exact scale)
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
  have divided: "(mode*reflected+inlet) div 2^bits = out"
    by (rule xor_oct_ordered_block_division[OF source_word block word_bound width])
  show ?thesis using clang_xor_one_row_guarded_word(2)[OF source reflected mode inlet bits multiply product outlet]
    divided by simp
qed

text \<open>The low-first block is the existing ordered carry owner. These facts
connect its actual product digits to the imported row without assuming a
separate bound on the block result. The native selected control flow and
its mask test are not part of the captured row.\<close>
lemma xor_oct_mul_block_digits_bounded:
  "\<forall>d \<in> set (snd (xor_oct_mul_block m ds c)). d < 8"
proof (induction ds arbitrary: c)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  let ?next = "(m * d + c) div 8"
  obtain out rest where result: "xor_oct_mul_block m ds ?next = (out, rest)"
    by (cases "xor_oct_mul_block m ds ?next") auto
  have "\<forall>x \<in> set rest. x < 8" using Cons.IH[of ?next] result by simp
  then show ?case by (simp add: result)
qed

lemma xor_oct_value_bounded:
  assumes "\<forall>d \<in> set ds. d < 8"
  shows "xor_oct_value ds < 8^length ds"
  using assms
proof (induction ds)
  case Nil then show ?case by simp
next
  case (Cons d ds)
  have h: "d < 8" and t: "\<forall>x \<in> set ds. x < 8" using Cons.prems by simp_all
  have "d + 8 * xor_oct_value ds < 8 * 8^length ds" using h Cons.IH[OF t] by linarith
  then show ?case by (simp only: xor_oct_value.simps length_Cons power_Suc)
qed

theorem clang_xor_selected_ordered_outlet:
  fixes source reflected width mode inlet :: nat
  assumes width: "1 \<le> width" "width \<le> 20"
    and mode: "mode = 2 \<or> mode = 3" and inlet: "inlet < mode"
    and source: "source < 2^(3*width)" and reflected: "reflected < 2^(3*width)"
    and word: "reflected = xor_oct_value ds" and length: "length ds = width"
    and block: "xor_oct_mul_block mode ds inlet = (out, product_digits)"
  shows "clang_xor_word_outlet reflected mode inlet (3*width) = out"
proof -
  have digits: "\<forall>d \<in> set product_digits. d < 8"
    using xor_oct_mul_block_digits_bounded[where m=mode and ds=ds and c=inlet] block by simp
  have product_length: "length product_digits = length ds"
    using xor_oct_mul_length[where m=mode and ds=ds and c=inlet] block by simp
  have bounded: "xor_oct_value product_digits < 8^length ds"
    using xor_oct_value_bounded[OF digits] product_length by simp
  have scale: "(2::nat)^(3*width) = 8^length ds"
    using length by (simp add: power_mult)
  have divided: "(mode*reflected+inlet) div 2^(3*width) = out"
    by (rule xor_oct_ordered_block_division[OF word block bounded scale])
  show ?thesis
    using clang_xor_selected_guarded(2)[OF width mode inlet source reflected] divided by simp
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
  have source64: "source < 2^64" by (rule less_trans[OF source]) simp
  have reflected64: "reflected < 2^64" by (rule less_trans[OF reflected]) simp
  have mode32: "mode < 2^32" using mode by auto
  have inlet32: "inlet < 2^32" by (rule less_trans[OF inlet mode32])
  have product64: "?product < 2^64" by (rule less_trans[OF product_small]) simp
  have multiply64: "mode*reflected < 2^64"
    by (rule le_less_trans[OF le_add1 product64])
  have outlet32: "?product div 2^3 < 2^32"
    by (rule le_less_trans[OF div_le_dividend], rule less_trans[OF product_small]) simp
  have shift: "(3::nat) < 64" by simp
  note row = clang_xor_one_row_guarded_word[OF source64 reflected64 mode32 inlet32 shift
      multiply64 product64 outlet32]
  show "clang_xor_word_digits source reflected mode inlet 7 = source XOR octal_product_digit mode reflected inlet"
    using row(1)[unfolded take_bit_xor] source
    by (simp add: take_bit_eq_mod octal_product_digit_def)
  show "clang_xor_word_outlet reflected mode inlet 3 = octal_carry_step mode reflected inlet"
    using row(2) by (simp add: octal_carry_step_def)
qed

ML \<open>
  val checked = @{thms clang_xor_word_digits_def clang_xor_word_outlet_def
    clang_xor_one_row_guarded_word clang_xor_word_outlet_from_ordered_block
    clang_xor_one_row_single_column clang_xor_selected_guarded
    clang_xor_selected_signed_source xor_oct_ordered_block_division
    xor_oct_mul_block_digits_bounded
    xor_oct_value_bounded clang_xor_selected_ordered_outlet};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted imported XOR row";
\<close>
end
