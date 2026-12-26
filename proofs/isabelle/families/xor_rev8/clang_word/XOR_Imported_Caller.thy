theory XOR_Imported_Caller
  imports XOR_Imported_Word_Check
begin

unbundle bit_operations_syntax

text \<open>Guard expressions are emitted from the checked typed C++ caller.
  Natural inputs are restricted to the corresponding unsigned widths; the
  remaining connection to CPython and machine code is not asserted here.\<close>
definition clang_xor_selected_bits :: "nat \<Rightarrow> nat" where
  "clang_xor_selected_bits width = (3 * width)"

definition clang_xor_selected_mask :: "nat \<Rightarrow> nat" where
  "clang_xor_selected_mask bits = ((1 * 2^bits) - 1)"

definition clang_xor_selected_admitted :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "clang_xor_selected_admitted source reflected width mode inlet \<longleftrightarrow>
    source < 2^64 \<and> reflected < 2^64 \<and> width < 2^32 \<and> mode < 2^32 \<and> inlet < 2^32 \<and>
    (let bits = clang_xor_selected_bits width; mask = clang_xor_selected_mask bits in
      \<not> (((width < 1) \<or> (width > 20)) \<or> (((mode \<noteq> 2) \<and> (mode \<noteq> 3)) \<and> (mode \<noteq> 93))) \<and> \<not> (((source OR reflected) AND ((2^64 - 1) XOR mask)) \<noteq> 0) \<and> \<not> ((mode = 93) \<or> (inlet \<ge> mode)))"

definition clang_xor_selected_response :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option" where
  "clang_xor_selected_response source reflected width mode inlet =
    (if clang_xor_selected_admitted source reflected width mode inlet then
      (let bits = clang_xor_selected_bits width; mask = clang_xor_selected_mask bits in
        Some (clang_xor_word_digits source reflected mode inlet mask,
          clang_xor_word_outlet reflected mode inlet bits)) else None)"

text \<open>The standard-library bit-width is modeled as the least power-of-two
  bound, including zero. The typed call and arithmetic are source-derived;
  correctness of the particular standard-library implementation is a
  separate trust obligation.\<close>
definition clang_xor_bit_width :: "nat \<Rightarrow> nat" where
  "clang_xor_bit_width digits = (LEAST n. digits < 2^n)"

definition clang_xor_word_extent :: "nat \<Rightarrow> nat" where
  "clang_xor_word_extent digits = ((((clang_xor_bit_width digits) + 2) div 3) mod 2^32)"

definition clang_xor_selected_response_extent ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat \<times> nat) option" where
  "clang_xor_selected_response_extent source reflected width mode inlet =
    (case clang_xor_selected_response source reflected width mode inlet of
      None \<Rightarrow> None | Some (digits,outlet) \<Rightarrow> Some (digits,outlet,clang_xor_word_extent digits))"

lemma clang_xor_bit_width_zero: "clang_xor_bit_width 0 = 0"
  unfolding clang_xor_bit_width_def by (rule Least_equality) simp_all

lemma clang_xor_extent_zero: "clang_xor_word_extent 0 = 0"
  by (simp add: clang_xor_word_extent_def clang_xor_bit_width_zero)

lemma clang_xor_bit_width_bound:
  assumes "digits < 2^bits"
  shows "clang_xor_bit_width digits \<le> bits"
  unfolding clang_xor_bit_width_def by (rule Least_le, rule assms)

lemma clang_xor_extent_bound:
  assumes "digits < 2^(3*width)"
  shows "clang_xor_word_extent digits \<le> width"
proof -
  have bits: "clang_xor_bit_width digits \<le> 3*width"
    by (rule clang_xor_bit_width_bound[OF assms])
  have numerator: "clang_xor_bit_width digits + 2 \<le> 3*width+2" using bits by simp
  have quotient: "(clang_xor_bit_width digits + 2) div 3 \<le> width"
    using numerator by presburger
  show ?thesis unfolding clang_xor_word_extent_def
    by (rule order_trans[OF mod_less_eq_dividend quotient])
qed

lemma clang_xor_extent_signed_intermediate:
  assumes digits: "digits < 2^(3*width)" and width: "width \<le> 20"
  shows "clang_xor_bit_width digits + 2 < 2^31"
proof -
  have bits: "clang_xor_bit_width digits \<le> 3*width"
    by (rule clang_xor_bit_width_bound[OF digits])
  have "clang_xor_bit_width digits + 2 \<le> 62" using bits width by linarith
  then show ?thesis by (rule le_less_trans) simp
qed

lemma clang_xor_word_mask_bound:
  fixes x :: nat
  assumes word: "x < 2^64" and width: "bits \<le> 64"
    and clear: "x AND ((2^64-1) XOR (2^bits-1)) = 0"
  shows "x < 2^bits"
proof -
  have bounded: "take_bit 64 x = x"
    using word by (simp only: take_bit_nat_eq_self_iff)
  have truncated: "take_bit bits x = x"
  proof (rule bit_eqI)
    fix i assume "possible_bit TYPE(nat) i"
    have hi: "bit x i \<Longrightarrow> i < 64"
      using bounded by (metis bit_take_bit_iff)
    have mask_bit: "\<And>n. bit ((2::nat)^n - 1) i \<longleftrightarrow> i < n"
      by (simp only: mask_eq_exp_minus_1[symmetric] bit_mask_iff possible_bit_nat; blast)
    have zero: "\<not> bit (x AND ((2^64-1) XOR (2^bits-1))) i"
      using clear by simp
    show "bit (take_bit bits x) i \<longleftrightarrow> bit x i"
      using hi zero unfolding bit_take_bit_iff bit_and_iff bit_xor_iff mask_bit by blast
  qed
  show ?thesis using truncated by (simp only: take_bit_nat_eq_self_iff)
qed

lemma clang_xor_selected_admission_bounds:
  assumes admitted: "clang_xor_selected_admitted source reflected width mode inlet"
  shows "1 \<le> width" "width \<le> 20" "mode = 2 \<or> mode = 3"
    "inlet < mode" "source < 2^(3*width)" "reflected < 2^(3*width)"
proof -
  note raw = admitted[unfolded clang_xor_selected_admitted_def]
  note body = raw[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note guards = body[unfolded Let_def clang_xor_selected_bits_def clang_xor_selected_mask_def mult_1_left]
  note geometry = guards[THEN conjunct1, unfolded de_Morgan_disj]
  note extent = guards[THEN conjunct2, THEN conjunct1]
  note selected = guards[THEN conjunct2, THEN conjunct2, unfolded de_Morgan_disj]
  have limits: "1 \<le> width" "width \<le> 20" "inlet < mode"
    using geometry selected by (auto simp only: not_less not_le)
  have multiplier: "mode = 2 \<or> mode = 3" using geometry selected by blast
  have clear: "(source OR reflected) AND ((2^64-1) XOR (2^(3*width)-1)) = 0"
    using extent by blast
  note facts = raw[THEN conjunct1] raw[THEN conjunct2, THEN conjunct1]
    limits(1,2) multiplier limits(3) clear
  have bits: "3*width \<le> 64" using facts(4) by linarith
  have source_clear: "source AND ((2^64-1) XOR (2^(3*width)-1)) = 0"
  proof (rule bit_eqI)
    fix i assume "possible_bit TYPE(nat) i"
    have zero: "\<not> bit ((source OR reflected) AND ((2^64-1) XOR (2^(3*width)-1))) i"
      using facts(7) by simp
    show "bit (source AND ((2^64-1) XOR (2^(3*width)-1))) i \<longleftrightarrow> bit (0::nat) i"
      using zero by (auto simp: bit_simps)
  qed
  have reflected_clear: "reflected AND ((2^64-1) XOR (2^(3*width)-1)) = 0"
  proof (rule bit_eqI)
    fix i assume "possible_bit TYPE(nat) i"
    have zero: "\<not> bit ((source OR reflected) AND ((2^64-1) XOR (2^(3*width)-1))) i"
      using facts(7) by simp
    show "bit (reflected AND ((2^64-1) XOR (2^(3*width)-1))) i \<longleftrightarrow> bit (0::nat) i"
      using zero by (auto simp: bit_simps)
  qed
  show "1 \<le> width" "width \<le> 20" "mode = 2 \<or> mode = 3" "inlet < mode"
    using facts by blast+
  show "source < 2^(3*width)" by (rule clang_xor_word_mask_bound[OF facts(1) bits source_clear])
  show "reflected < 2^(3*width)" by (rule clang_xor_word_mask_bound[OF facts(2) bits reflected_clear])
qed

theorem clang_xor_admitted_ordered_response:
  assumes admitted: "clang_xor_selected_admitted source reflected width mode inlet"
    and word: "reflected = xor_oct_value ds" and length: "length ds = width"
    and block: "xor_oct_mul_block mode ds inlet = (out, product_digits)"
  shows "clang_xor_selected_response source reflected width mode inlet =
    Some (take_bit (3*width) (source XOR (mode*reflected+inlet)), out)"
proof -
  note bounds = clang_xor_selected_admission_bounds[OF admitted]
  have row: "clang_xor_word_digits source reflected mode inlet (2^(3*width)-1) =
      take_bit (3*width) (source XOR (mode*reflected+inlet))"
    using clang_xor_selected_guarded(1)[OF bounds] .
  have outlet: "clang_xor_word_outlet reflected mode inlet (3*width) = out"
    by (rule clang_xor_selected_ordered_outlet[OF bounds word length block])
  show ?thesis using admitted row outlet
    unfolding clang_xor_selected_response_def clang_xor_selected_bits_def
      clang_xor_selected_mask_def by (simp only: if_True Let_def mult_1)
qed

corollary clang_xor_admitted_ordered_response_extent:
  assumes admitted: "clang_xor_selected_admitted source reflected width mode inlet"
    and word: "reflected = xor_oct_value ds" and length: "length ds = width"
    and block: "xor_oct_mul_block mode ds inlet = (out, product_digits)"
  defines "digits \<equiv> take_bit (3*width) (source XOR (mode*reflected+inlet))"
  shows "clang_xor_selected_response_extent source reflected width mode inlet =
      Some (digits,out,clang_xor_word_extent digits)"
    and "clang_xor_word_extent digits \<le> width"
proof -
  have response: "clang_xor_selected_response source reflected width mode inlet = Some (digits,out)"
    using clang_xor_admitted_ordered_response[OF admitted word length block]
    unfolding digits_def .
  show "clang_xor_selected_response_extent source reflected width mode inlet =
      Some (digits,out,clang_xor_word_extent digits)"
    unfolding clang_xor_selected_response_extent_def response by simp
  have "digits < 2^(3*width)" unfolding digits_def by (rule take_bit_nat_less_exp)
  then show "clang_xor_word_extent digits \<le> width" by (rule clang_xor_extent_bound)
qed

ML \<open>
  val checked = @{thms clang_xor_selected_bits_def clang_xor_selected_mask_def
    clang_xor_selected_admitted_def clang_xor_selected_response_def
    clang_xor_word_mask_bound clang_xor_selected_admission_bounds
    clang_xor_admitted_ordered_response clang_xor_bit_width_def
    clang_xor_word_extent_def clang_xor_selected_response_extent_def
    clang_xor_bit_width_zero clang_xor_extent_zero clang_xor_bit_width_bound
    clang_xor_extent_bound clang_xor_extent_signed_intermediate
    clang_xor_admitted_ordered_response_extent};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted XOR caller definitions";
\<close>
end
