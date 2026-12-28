theory Five_Reverse_H_SLP_Band
  imports Five_Reverse.Five_Reverse_Point_Receiving
    Five_Reverse_H_Packed_Readout.Five_Reverse_H_Packed_Readout
    Double_Reverse_Temporal_Refinement.Double_Reverse_Reflected_SLP_Endpoint
begin

text \<open>The bounded reader's two requested digits are the low and high
halves of the existing ordered base-100 scale action. The previous-cell
carry is source data, including the zero at the left exterior.\<close>

lemma five_scaled_cell_at:
  fixes cells :: "nat list" and inlet j :: nat
  assumes valid: "list_all (\<lambda>c. c < 100) cells"
    and carry: "inlet < 5" and index: "j < length cells"
  shows "reflected_decimal_cells_run 5 inlet cells ! j =
    (5 * (cells ! j)) mod 100 + (if j=0 then inlet else cells ! (j-1) div 20)"
  using valid carry index
proof (induction cells arbitrary: inlet j)
  case Nil
  then show ?case by simp
next
  case (Cons c cs)
  have cell: "c < 100" and tail: "list_all (\<lambda>c. c < 100) cs"
    using Cons.prems(1) by simp_all
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have emission: "(5*c+inlet) mod 100 = (5*c) mod 100 + inlet"
    by (rule reflected_decimal_cell_emission[OF factor Cons.prems(2)])
  have next_carry: "(5*c+inlet) div 100 = c div 20"
    using reflected_decimal_cell_carry_independent[OF factor Cons.prems(2), of c] by simp
  have bound: "c div 20 < 5" using cell by arith
  show ?case
  proof (cases j)
    case 0
    then show ?thesis using emission by simp
  next
    case (Suc k)
    have inside: "k < length cs" using Cons.prems(3) Suc by simp
    have ih: "reflected_decimal_cells_run 5 (c div 20) cs ! k =
      (5 * (cs ! k)) mod 100 + (if k=0 then c div 20 else cs ! (k-1) div 20)"
      by (rule Cons.IH[OF tail bound inside])
    show ?thesis using ih next_carry Suc by (cases k) simp_all
  qed
qed

lemma five_indexed_cell_arithmetic:
  fixes current carry :: nat
  assumes "current < 100" "carry < 5"
  shows "((5*current) mod 100 + carry) mod 10 =
      (5*(current mod 10)+carry) mod 10"
    "((5*current) mod 100 + carry) div 10 =
      (5*(current div 10)+(5*(current mod 10)+carry) div 10) mod 10"
proof -
  let ?t = "5*current+carry"
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have emission: "?t mod 100 = (5*current) mod 100 + carry"
    by (rule reflected_decimal_cell_emission[OF factor assms(2)])
  have source_split: "current = (current div 10)*10 + current mod 10"
    using div_mult_mod_eq[of current 10] by simp
  have expanded: "?t = 10*(5*(current div 10)) + (5*(current mod 10)+carry)"
  proof -
    have "?t = 5*((current div 10)*10+current mod 10)+carry"
      by (rule arg_cong[OF source_split, where f="\<lambda>x. 5*x+carry"])
    also have "... = 10*(5*(current div 10)) + (5*(current mod 10)+carry)"
      by (simp only: algebra_simps)
    finally show ?thesis .
  qed
  have quotient: "?t div 10 = 5*(current div 10) + (5*(current mod 10)+carry) div 10"
    by (subst expanded) simp
  have remainder: "?t mod 10 = (5*(current mod 10)+carry) mod 10"
    by (subst expanded) (simp only: mod_mult_self4)
  have low: "(?t mod 100) mod 10 = ?t mod 10"
    by (rule mod_mod_cancel) simp
  have split: "?t mod 100 = 10*(?t div 10 mod 10) + ?t mod 10"
    using mod_mult2_eq[of ?t 10 10] by simp
  have small: "?t mod 10 < 10" by simp
  have high: "(?t mod 100) div 10 = ?t div 10 mod 10"
    by (subst split) (simp add: div_less[OF small])
  show "((5*current) mod 100 + carry) mod 10 =
      (5*(current mod 10)+carry) mod 10"
    using emission low remainder by simp
  show "((5*current) mod 100 + carry) div 10 =
      (5*(current div 10)+(5*(current mod 10)+carry) div 10) mod 10"
    using emission high quotient by simp
qed

theorem five_slp_indexed_scaled_cell:
  fixes source :: double_reverse_source_slp and cells :: "nat list"
    and j current previous first second :: nat
  assumes valid: "list_all (\<lambda>c. c < 100) (double_reverse_source_slp_word source)"
    and inside: "j < double_reverse_source_slp_length source"
  defines "cells \<equiv> double_reverse_source_slp_word source"
    and "current \<equiv> cells ! j"
    and "previous \<equiv> (if j=0 then 0 else cells ! (j-1))"
    and "first \<equiv> 5*(current mod 10) + previous div 20"
    and "second \<equiv> 5*(current div 10) + first div 10"
  shows "(double_reverse_source_slp_word (reflected_slp_scale_cells 5 source) ! j) mod 10 =
      first mod 10"
    "(double_reverse_source_slp_word (reflected_slp_scale_cells 5 source) ! j) div 10 =
      second mod 10"
proof -
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have index: "j < length cells" using inside
    by (simp only: cells_def double_reverse_source_slp_word_length)
  have cell: "current < 100"
    using valid index unfolding current_def cells_def by (simp add: list_all_iff)
  have previous: "previous < 100"
  proof (cases "j=0")
    case True then show ?thesis by (simp add: previous_def)
  next
    case False
    have "j-1 < length cells" using index False by arith
    then show ?thesis using valid False unfolding previous_def cells_def
      by (simp add: list_all_iff)
  qed
  have carry: "previous div 20 < 5" using previous by arith
  have cells_valid: "list_all (\<lambda>c. c < 100) cells" using valid by (simp only: cells_def)
  have initial: "(0::nat) < 5" by simp
  note run = five_scaled_cell_at[OF cells_valid initial index]
  have same_value: "double_reverse_source_slp_word (reflected_slp_scale_cells 5 source) ! j =
      (5*current) mod 100 + previous div 20"
    using run reflected_slp_scale_cells_exact[OF factor valid]
    by (simp add: cells_def current_def previous_def)
  note arithmetic = five_indexed_cell_arithmetic[OF cell carry]
  show "(double_reverse_source_slp_word (reflected_slp_scale_cells 5 source) ! j) mod 10 =
      first mod 10"
    using same_value arithmetic(1) by (simp only: first_def)
  show "(double_reverse_source_slp_word (reflected_slp_scale_cells 5 source) ! j) div 10 =
      second mod 10"
    using same_value arithmetic(2) by (simp only: first_def second_def)
qed

lemma five_scaled_run_length:
  fixes cells :: "nat list" and inlet :: nat
  assumes valid: "list_all (\<lambda>c. c < 100) cells" and nonempty: "cells \<noteq> []"
    and carry: "inlet < 5"
  shows "length (reflected_decimal_cells_run 5 inlet cells) = length cells +
    (if last cells div 20 = 0 then 0 else 1)"
  using valid nonempty carry
proof (induction cells arbitrary: inlet)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  have cell: "c < 100" and tail: "list_all (\<lambda>c. c < 100) cs"
    using Cons.prems(1) by simp_all
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have next_carry: "(5*c+inlet) div 100 = c div 20"
    using reflected_decimal_cell_carry_independent[OF factor Cons.prems(3), of c] by simp
  have bound: "c div 20 < 5" using cell by arith
  note induction_hypothesis = Cons.IH
  note run_prems = Cons.prems
  show ?case
  proof (cases cs)
    case Nil then show ?thesis using next_carry by simp
  next
    case (Cons d ds)
    have nonempty_tail: "cs \<noteq> []" using Cons by simp
    note ih = induction_hypothesis[OF tail nonempty_tail bound]
    show ?thesis using ih next_carry Cons by simp
  qed
qed

lemma five_scaled_run_high_carry:
  fixes cells :: "nat list" and inlet :: nat
  assumes valid: "list_all (\<lambda>c. c < 100) cells" and nonempty: "cells \<noteq> []"
    and carry: "inlet < 5" and high: "last cells div 20 \<noteq> 0"
  shows "last (reflected_decimal_cells_run 5 inlet cells) = last cells div 20"
  using valid nonempty carry high
proof (induction cells arbitrary: inlet)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  have cell: "c < 100" and tail: "list_all (\<lambda>c. c < 100) cs"
    using Cons.prems(1) by simp_all
  have factor: "(5::nat) = 2 \<or> 5 = 5" by simp
  have next_carry: "(5*c+inlet) div 100 = c div 20"
    using reflected_decimal_cell_carry_independent[OF factor Cons.prems(3), of c] by simp
  have bound: "c div 20 < 5" using cell by arith
  note induction_hypothesis = Cons.IH
  note run_prems = Cons.prems
  show ?case
  proof (cases cs)
    case Nil then show ?thesis using next_carry run_prems(4) by simp
  next
    case (Cons d ds)
    have nonempty_tail: "cs \<noteq> []" using Cons by simp
    have high_tail: "last cs div 20 \<noteq> 0" using run_prems(4) Cons by simp
    note ih = induction_hypothesis[OF tail nonempty_tail bound high_tail]
    show ?thesis using ih next_carry Cons by simp
  qed
qed

lemma five_scaled_run_top_without_carry:
  fixes cells :: "nat list"
  assumes valid: "list_all (\<lambda>c. c < 100) cells" and nonempty: "cells \<noteq> []"
    and high: "last cells div 20 = 0"
  shows "last (reflected_decimal_cells_run 5 0 cells) =
    (5 * last cells) mod 100 +
      (if length cells = 1 then 0 else cells ! (length cells-2) div 20)"
proof -
  have inlet: "(0::nat) < 5" by simp
  have positive: "0 < length cells" using nonempty by simp
  have size: "length (reflected_decimal_cells_run 5 0 cells) = length cells"
    using five_scaled_run_length[OF valid nonempty inlet] high by simp
  have index: "length cells-1 < length cells" using positive by arith
  note cell = five_scaled_cell_at[OF valid inlet index]
  have run_nonempty: "reflected_decimal_cells_run 5 0 cells \<noteq> []"
    using size positive by auto
  have last_run: "last (reflected_decimal_cells_run 5 0 cells) =
      reflected_decimal_cells_run 5 0 cells ! (length cells-1)"
    using last_conv_nth[OF run_nonempty] by (simp only: size)
  have last_source: "cells ! (length cells-1) = last cells"
    using nonempty by (simp add: last_conv_nth)
  have zero_index: "length cells-1 = 0 \<longleftrightarrow> length cells = 1"
    using positive by arith
  have previous_index: "length cells-1-1 = length cells-2"
    by (simp only: diff_diff_add)
  show ?thesis using cell last_run last_source
    by (simp only: zero_index previous_index; metis)
qed

lemma five_msd_cells_length:
  "length (concat (map (\<lambda>c. [c div 10, c mod 10]) cells)) = 2 * length cells"
  by (induction cells) simp_all

theorem five_slp_indexed_physical_width:
  fixes source :: double_reverse_source_slp and cells out :: "nat list"
    and high previous top :: nat
  assumes valid: "list_all (\<lambda>c. c < 100) (double_reverse_source_slp_word source)"
    and nonempty: "double_reverse_source_slp_word source \<noteq> []"
    and normalized: "last (double_reverse_source_slp_word source) > 0"
  defines "cells \<equiv> double_reverse_source_slp_word source"
    and "high \<equiv> last cells"
    and "previous \<equiv> (if length cells=1 then 0 else cells ! (length cells-2))"
    and "top \<equiv> (5*high) mod 100 + previous div 20"
    and "out \<equiv> reflected_msd_drop_one_zero
      (double_reverse_source_slp_word (reflected_slp_cell_digits (reflected_slp_scale_cells 5 source)))"
  shows "int (length out) = 2 * int (length cells) +
    (if high div 20 \<noteq> 0 then 1 else if top < 10 then -1 else 0)"
proof -
  let ?run = "reflected_decimal_cells_run 5 0 cells"
  let ?raw = "concat (map (\<lambda>c. [c div 10, c mod 10]) (rev ?run))"
  have factor: "(5::nat) = 2 \<or> 5 = 5" and inlet: "(0::nat) < 5" by simp_all
  have cells_valid: "list_all (\<lambda>c. c < 100) cells" using valid by (simp only: cells_def)
  have cells_nonempty: "cells \<noteq> []" using nonempty by (simp add: cells_def)
  have pos: "0 < length cells" using cells_nonempty by simp
  have run_len: "length ?run = length cells + (if high div 20 = 0 then 0 else 1)"
    using five_scaled_run_length[OF cells_valid cells_nonempty inlet] by (simp only: high_def)
  have run_nonempty: "?run \<noteq> []" using run_len pos by auto
  have raw_len: "length ?raw = 2 * length ?run" by (simp only: five_msd_cells_length length_rev)
  obtain a rest where reverse: "rev ?run = a # rest" using run_nonempty by (cases "rev ?run") auto
  have a: "a = last ?run" using reverse by (metis hd_rev list.sel(1))
  have raw_nonempty: "?raw \<noteq> []" using reverse by simp
  have head: "hd ?raw = last ?run div 10"
    by (subst reverse) (simp only: list.map concat.simps append_Cons list.sel a)
  have output_eq: "out = reflected_msd_drop_one_zero ?raw"
    by (simp only: out_def reflected_slp_scaled_decimal_exact[OF factor valid] cells_def)
  have output_len: "length out = length ?raw - (if hd ?raw = 0 then 1 else 0)"
    unfolding output_eq using raw_nonempty
    by (cases ?raw) (auto simp: reflected_msd_drop_one_zero_def)
  have raw_positive: "0 < length ?raw" using raw_nonempty by simp
  have one_le: "1 \<le> length ?raw" using Suc_leI[OF raw_positive] by (simp only: One_nat_def)
  have cast_minus: "int (length ?raw-1) = int (length ?raw)-1"
    by (subst of_nat_diff[OF one_le]) simp
  have cast_output: "int (length out) = int (length ?raw) -
      (if hd ?raw = 0 then 1 else 0)"
  proof (cases "hd ?raw = 0")
    case True
    have length_eq: "length out = length ?raw - 1" using output_len True by simp
    show ?thesis using True length_eq cast_minus by simp
  next
    case False
    show ?thesis using False output_len by simp
  qed
  show ?thesis
  proof (cases "high div 20 = 0")
    case True
    have top_run: "last ?run = top"
      using five_scaled_run_top_without_carry[OF cells_valid cells_nonempty]
        True by (cases "length cells = 1") (simp_all add: high_def previous_def top_def)
    have top_zero: "last ?run div 10 = 0 \<longleftrightarrow> top < 10"
      using top_run by (simp add: div_eq_0_iff)
    show ?thesis using True run_len raw_len cast_output head top_zero pos by (simp; linarith)
  next
    case False
    have last_member: "last cells \<in> set cells" by (rule last_in_set[OF cells_nonempty])
    have high_bound: "high < 100" using cells_valid last_member
      by (auto simp: list_all_iff high_def)
    have last: "last ?run = high div 20"
      using five_scaled_run_high_carry[OF cells_valid cells_nonempty inlet] False
      by (simp add: high_def)
    have small: "high div 20 < 10" using high_bound by arith
    have zero: "last ?run div 10 = 0" using last small by simp
    show ?thesis using False run_len raw_len cast_output head zero pos by (simp; linarith)
  qed
qed

lemma five_padded_drop_one_msd_zero:
  "reflected_padded_source (rev (reflected_msd_drop_one_zero digits)) i =
    reflected_padded_source (rev digits) i"
proof (cases digits)
  case Nil then show ?thesis by (simp add: reflected_msd_drop_one_zero_def)
next
  case (Cons d ds)
  show ?thesis
  proof (cases "d=0")
    case True
    then show ?thesis using Cons
      by (auto simp: reflected_msd_drop_one_zero_def reflected_padded_source_def nth_append)
  next
    case False then show ?thesis using Cons by (simp add: reflected_msd_drop_one_zero_def)
  qed
qed

lemma five_padded_cells_even:
  "reflected_padded_source (reflected_lsd_digits_of_cells cells) (2*j) =
    (if j < length cells then cells ! j mod 10 else 0)"
proof (induction cells arbitrary: j)
  case Nil then show ?case by (simp add: reflected_padded_source_def)
next
  case (Cons c cs)
  show ?case
  proof (cases j)
    case 0 then show ?thesis by (simp add: reflected_padded_source_def)
  next
    case (Suc k)
    have index: "2*Suc k = Suc (Suc (2*k))" by simp
    show ?thesis by (simp only: Suc index reflected_lsd_digits_of_cells.simps
      reflected_padded_source_cons length_Cons nth_Cons_Suc Suc_less_eq Cons.IH)
  qed
qed

lemma five_padded_cells_odd:
  "reflected_padded_source (reflected_lsd_digits_of_cells cells) (2*j+1) =
    (if j < length cells then cells ! j div 10 else 0)"
proof (induction cells arbitrary: j)
  case Nil then show ?case by (simp add: reflected_padded_source_def)
next
  case (Cons c cs)
  show ?case
  proof (cases j)
    case 0 then show ?thesis by (simp add: reflected_padded_source_def)
  next
    case (Suc k)
    have index: "2*Suc k+1 = Suc (Suc (2*k+1))" by simp
    show ?thesis by (simp only: Suc index reflected_lsd_digits_of_cells.simps
      reflected_padded_source_cons length_Cons nth_Cons_Suc Suc_less_eq Cons.IH)
  qed
qed

lemma five_indexed_cell_seam:
  fixes current previous :: nat
  assumes "current < 100" "previous < 100"
  shows "(5*(current div 10)+(5*(current mod 10)+previous div 20) div 10) div 10 =
    current div 20"
proof -
  have carry_bound: "previous div 20 < 5"
    using assms(2) by (simp add: div_less_iff_less_mult)
  have low_bound: "(current mod 10) div 2 < 5"
    by (simp add: div_less_iff_less_mult)
  have low_carry: "(5*(current mod 10)+previous div 20) div 10 = (current mod 10) div 2"
    by (rule five_packed_scale_digit(2)[OF carry_bound])
  have high_carry: "(5*(current div 10)+(current mod 10) div 2) div 10 =
      (current div 10) div 2"
    by (rule five_packed_scale_digit(2)[OF low_bound])
  have split: "current div 20 = (current div 10) div 2"
    using div_mult2_eq[of current 10 2] by simp
  show ?thesis by (simp only: low_carry high_carry split)
qed

text \<open>These are the exact indexed digit equations of the formal
scale source, including its actual terminal high carry and the padded
exterior. The model does not identify Python's node handles with HOL SLPs.\<close>

theorem five_slp_indexed_physical_digits:
  fixes source :: double_reverse_source_slp and cells physical :: "nat list"
    and j i current previous first second :: nat
  assumes valid: "list_all (\<lambda>c. c < 100) (double_reverse_source_slp_word source)"
    and nonempty: "double_reverse_source_slp_word source \<noteq> []"
    and normalized: "last (double_reverse_source_slp_word source) > 0"
  defines "cells \<equiv> double_reverse_source_slp_word source"
    and "physical \<equiv> rev (reflected_msd_drop_one_zero
      (double_reverse_source_slp_word (reflected_slp_cell_digits (reflected_slp_scale_cells 5 source))))"
    and "current \<equiv> cells ! j"
    and "previous \<equiv> (if j=0 then 0 else cells ! (j-1))"
    and "first \<equiv> 5*(current mod 10) + previous div 20"
    and "second \<equiv> 5*(current div 10) + first div 10"
  shows "j < length cells \<Longrightarrow> reflected_padded_source physical (2*j) = first mod 10"
    "j < length cells \<Longrightarrow> reflected_padded_source physical (2*j+1) = second mod 10"
    "last cells div 20 \<noteq> 0 \<Longrightarrow>
      reflected_padded_source physical (2*length cells) = last cells div 20"
    "length physical \<le> i \<Longrightarrow> reflected_padded_source physical i = 0"
    "j < length cells \<Longrightarrow> second div 10 = current div 20"
proof -
  let ?run = "reflected_decimal_cells_run 5 0 cells"
  let ?raw = "double_reverse_source_slp_word (reflected_slp_cell_digits (reflected_slp_scale_cells 5 source))"
  have factor: "(5::nat) = 2 \<or> 5 = 5" and inlet: "(0::nat) < 5" by simp_all
  have cells_valid: "list_all (\<lambda>c. c < 100) cells" using valid by (simp only: cells_def)
  have cells_nonempty: "cells \<noteq> []" using nonempty by (simp add: cells_def)
  have raw_word: "?raw = concat (map (\<lambda>cell. [cell div 10, cell mod 10]) (rev ?run))"
    by (simp only: reflected_slp_scaled_decimal_exact[OF factor valid] cells_def)
  have actual: "rev ?raw = reflected_lsd_digits_of_cells ?run"
    by (simp only: raw_word reflected_cell_digits_reverse)
  have padded: "reflected_padded_source physical k =
      reflected_padded_source (reflected_lsd_digits_of_cells ?run) k" for k
    by (simp only: physical_def five_padded_drop_one_msd_zero actual)
  have run_len: "length ?run = length cells + (if last cells div 20=0 then 0 else 1)"
    by (rule five_scaled_run_length[OF cells_valid cells_nonempty inlet])
  have run_bound: "j < length ?run" if "j < length cells"
    using that run_len by arith
  show "j < length cells \<Longrightarrow> reflected_padded_source physical (2*j) = first mod 10"
  proof -
    assume inside: "j < length cells"
    have session_index: "j < double_reverse_source_slp_length source"
      using inside by (simp only: cells_def double_reverse_source_slp_word_length)
    have cell: "(double_reverse_source_slp_word (reflected_slp_scale_cells 5 source) ! j) mod 10 = first mod 10"
      using five_slp_indexed_scaled_cell(1)[OF valid session_index]
      by (simp only: cells_def current_def previous_def first_def)
    show ?thesis using padded[of "2*j"] five_padded_cells_even[of ?run j]
      run_bound[OF inside] reflected_slp_scale_cells_exact[OF factor valid] cell
      by (simp only: cells_def if_True)
  qed
  show "j < length cells \<Longrightarrow> reflected_padded_source physical (2*j+1) = second mod 10"
  proof -
    assume inside: "j < length cells"
    have session_index: "j < double_reverse_source_slp_length source"
      using inside by (simp only: cells_def double_reverse_source_slp_word_length)
    have cell: "(double_reverse_source_slp_word (reflected_slp_scale_cells 5 source) ! j) div 10 = second mod 10"
      using five_slp_indexed_scaled_cell(2)[OF valid session_index]
      by (simp only: cells_def current_def previous_def first_def second_def)
    show ?thesis using padded[of "2*j+1"] five_padded_cells_odd[of ?run j]
      run_bound[OF inside] reflected_slp_scale_cells_exact[OF factor valid] cell
      by (simp only: cells_def if_True)
  qed
  show "last cells div 20 \<noteq> 0 \<Longrightarrow>
      reflected_padded_source physical (2*length cells) = last cells div 20"
  proof -
    assume high: "last cells div 20 \<noteq> 0"
    have width: "length ?run = Suc (length cells)" using run_len high by simp
    have index: "length cells < length ?run" using width by simp
    have run_nonempty: "?run \<noteq> []" using width by auto
    have last_index: "?run ! length cells = last ?run"
      using last_conv_nth[OF run_nonempty] width by simp
    have cell: "?run ! length cells = last cells div 20"
      by (rule trans[OF last_index five_scaled_run_high_carry[OF cells_valid cells_nonempty inlet high]])
    have high_bound: "last cells < 100" using cells_valid cells_nonempty
      by (auto simp: list_all_iff dest: last_in_set)
    have carry_bound: "last cells div 20 < 10" using high_bound by arith
    show ?thesis using padded[of "2*length cells"]
      five_padded_cells_even[of ?run "length cells"] index cell carry_bound by simp
  qed
  show "length physical \<le> i \<Longrightarrow> reflected_padded_source physical i = 0"
    by (simp add: reflected_padded_source_def)
  show "j < length cells \<Longrightarrow> second div 10 = current div 20"
  proof -
    assume inside: "j < length cells"
    have cell: "current < 100" using cells_valid inside
      by (simp add: current_def list_all_iff)
    have before: "previous < 100"
    proof (cases "j=0")
      case True then show ?thesis by (simp add: previous_def)
    next
      case False
      have "j-1 < length cells" using inside False by arith
      then show ?thesis using cells_valid False
        by (simp add: previous_def list_all_iff)
    qed
    show "second div 10 = current div 20"
      using five_indexed_cell_seam[OF cell before] by (simp only: first_def second_def)
  qed
qed

text \<open>The staged SLP publisher is the existing extensional HOL owner.
This theorem observes its actual normalized [2,0] stage source at an
arbitrary finite band. It does not identify an executable SLP arena or its
indexed reader with the formal publisher.\<close>

theorem five_H_slp_twelve_tick_band:
  fixes seed out physical :: "nat list" and source :: double_reverse_source_slp
    and start count :: nat
  assumes digits: "reflected_decimal seed"
    and canonical: "reflected_trim_high seed = seed"
  defines "source \<equiv> reflected_slp_digit_inlet (reflected_padded_E 5 seed)"
    and "out \<equiv> rev (reflected_slp_primary_digits 5 [2,0] source)"
    and "physical \<equiv> (reflected_physical_word 5 ^^ 12) seed"
  shows "reflected_decimal out"
    "\<And>i. reflected_padded_source out i = reflected_padded_source physical i"
    "map (\<lambda>i. reflected_padded_source out (start+i)) [0..<count] =
      map (\<lambda>i. reflected_padded_source physical (start+i)) [0..<count]"
proof -
  have five: "(5::nat) = 2 \<or> 5 = 5" by simp
  have inlet_digits: "reflected_decimal (reflected_padded_E 5 seed)"
    by (rule reflected_padded_E_decimal[OF five digits])
  have source_valid: "list_all (\<lambda>c. c < 100) (double_reverse_source_slp_word source)"
    unfolding source_def by (rule reflected_slp_digit_inlet_valid[OF inlet_digits])
  let ?stage = "reflected_slp_stages 5 [2,0] source"
  note stages = reflected_slp_stages_normalized[OF five source_valid, where levels="[2,0]"]
  have stage_digits: "reflected_decimal (reflected_slp_lsd_digits ?stage)"
    using reflected_pad_equiv_decimal[OF conjunct1[OF stages]] by blast
  have stage_valid: "list_all (\<lambda>c. c < 100) (double_reverse_source_slp_word ?stage)"
    by (rule reflected_lsd_digits_of_cells_valid_inverse[OF stage_digits])
  have raw_digits: "reflected_decimal (reflected_slp_untrimmed_digits 5 [2,0] source)"
    unfolding reflected_slp_untrimmed_digits_def
    by (rule reflected_slp_scaled_decimal_valid[OF five stage_valid])
  have primary_digits: "reflected_decimal (reflected_slp_primary_digits 5 [2,0] source)"
    using raw_digits unfolding reflected_slp_primary_digits_def
    by (cases "reflected_slp_untrimmed_digits 5 [2,0] source")
      (auto simp: reflected_msd_drop_one_zero_def)
  have output_digits: "reflected_decimal out"
    using primary_digits unfolding out_def by (simp add: list_all_iff)
  show "reflected_decimal out" by (rule output_digits)
  have physical_digits: "reflected_decimal ((reflected_physical_word 5 ^^ n) seed)" for n
    using digits by (induction n) (simp_all add: funpow.simps five_point_physical_decimal)
  have spans: "reflected_dyadic_spans [2,0] = 5"
    by (simp only: reflected_dyadic_spans.simps; simp)
  have clock: "2 * reflected_dyadic_spans [2,0] + 2 = 12" using spans by simp
  have slp_value: "decimal_lsd_value out =
      ((\<lambda>x. 5 * decimal_reverse x) ^^ 12) (decimal_lsd_value seed)"
    using reflected_slp_five_even_from_seed[OF digits canonical, where levels="[2,0]"]
    by (simp only: source_def out_def clock)
  have physical_value: "decimal_lsd_value physical =
      ((\<lambda>x. 5 * decimal_reverse x) ^^ 12) (decimal_lsd_value seed)"
    unfolding physical_def
    by (rule reflected_physical_clock_value[OF five digits canonical])
  have same_value: "decimal_lsd_value out = decimal_lsd_value physical"
    using slp_value physical_value by simp
  have same: "reflected_padded_source out i = reflected_padded_source physical i" for i
  proof -
    have left: "five_point_digit (decimal_lsd_value out) i = reflected_padded_source out i"
      by (rule five_point_word_digit[OF output_digits])
    have right: "five_point_digit (decimal_lsd_value physical) i = reflected_padded_source physical i"
      unfolding physical_def by (rule five_point_word_digit[OF physical_digits[of 12]])
    show ?thesis using left right same_value by simp
  qed
  show "reflected_padded_source out i = reflected_padded_source physical i" for i
    by (rule same)
  show "map (\<lambda>i. reflected_padded_source out (start+i)) [0..<count] =
      map (\<lambda>i. reflected_padded_source physical (start+i)) [0..<count]"
    by (simp only: same)
qed

ML \<open>
  val checked = @{thms five_scaled_cell_at five_indexed_cell_arithmetic
    five_slp_indexed_scaled_cell five_scaled_run_length five_scaled_run_high_carry
    five_scaled_run_top_without_carry five_slp_indexed_physical_width
    five_padded_drop_one_msd_zero five_padded_cells_even five_padded_cells_odd
    five_indexed_cell_seam five_slp_indexed_physical_digits five_H_slp_twelve_tick_band};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted staged H band";
\<close>

end
