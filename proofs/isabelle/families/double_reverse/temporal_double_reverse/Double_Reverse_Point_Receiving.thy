theory Double_Reverse_Point_Receiving
  imports Double_Reverse_Birth_Low_Collar Double_Reverse_Mixed_Adic_Quotient
    Double_Reverse_Temporal_Core.Double_Reverse_Source_Window_Refinement
begin

definition rev10_f_word :: "nat list \<Rightarrow> nat list" where
  "rev10_f_word source = double_reverse_four_port_closed_word
    (double_reverse_four_port_row source 0 0)"

lemma rev10_stencil_decimal:
  "list_all (\<lambda>d. d < 10) (double_reverse_four_port_t2_stencil_word previous source)"
  by (induction source arbitrary: previous)
    (simp_all add: double_reverse_t2_output_bounded)

lemma rev10_stencil_last_two:
  "last (double_reverse_four_port_t2_stencil_word previous (prefix @ [y,z])) =
    double_reverse_t2_digit y z 0"
proof (induction prefix arbitrary: previous)
  case Nil
  then show ?case by simp
next
  case (Cons a prefix)
  have nonempty: "double_reverse_four_port_t2_stencil_word a (prefix @ [y,z]) \<noteq> []"
    using double_reverse_t2_stencil_word_length[of a "prefix @ [y,z]"] by auto
  show ?case using Cons.IH[of a] nonempty by simp
qed

lemma rev10_f_word_stencil:
  assumes canonical: "double_reverse_canonical_source source"
  shows "rev10_f_word source =
    (if double_reverse_reverse_out (double_reverse_four_port_row source 0 0) = 1 then [1] else []) @
    double_reverse_four_port_t2_stencil_word 0 source @
    (if double_reverse_forward_out (double_reverse_four_port_row source 0 0) = 1 then [2] else [])"
proof -
  have decimal: "list_all (\<lambda>d. d < 10) source"
    using canonical by (simp add: double_reverse_canonical_source_def)
  show ?thesis using double_reverse_four_port_canonical_birth_word[OF canonical]
      double_reverse_four_port_stencil_radix5_selector[OF decimal, of 0]
    by (simp add: rev10_f_word_def)
qed

theorem rev10_f_word_canonical_from_border:
  assumes canonical: "double_reverse_canonical_source source"
    and length: "4 \<le> length source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
  shows "double_reverse_canonical_source (rev10_f_word source)"
proof -
  obtain a b interior y z where shape: "source = [a,b] @ interior @ [y,z]"
    by (rule double_reverse_word_four_split[OF length]) blast
  have edge: "(a,b,y,z) \<in> double_reverse_closed_border"
    using border shape by (simp add: double_reverse_word_border_def)
  have cases: "(a,b,y,z) = (1,7,4,2) \<or> (a,b,y,z) = (1,7,6,8) \<or>
      (a,b,y,z) = (1,7,8,8) \<or> (a,b,y,z) = (4,8,4,2) \<or>
      (a,b,y,z) = (4,8,6,8) \<or> (a,b,y,z) = (4,8,8,8) \<or>
      (a,b,y,z) = (4,9,4,2) \<or> (a,b,y,z) = (4,9,6,8) \<or>
      (a,b,y,z) = (4,9,8,8)"
    using edge by (simp add: double_reverse_closed_border_def)
  let ?core = "double_reverse_four_port_t2_stencil_word 0 source"
  have core_length: "length ?core = length source"
    by (rule double_reverse_t2_stencil_word_length)
  have nonempty: "?core \<noteq> []"
    using length core_length by auto
  have first: "0 < hd ?core"
    using cases by (auto simp: shape double_reverse_t2_digit_def)
  have last: "0 < last ?core"
    using cases rev10_stencil_last_two[of 0 "[a,b] @ interior" y z]
    by (auto simp: shape double_reverse_t2_digit_def)
  note word = rev10_f_word_stencil[OF canonical]
  show ?thesis using word nonempty first last rev10_stencil_decimal[of 0 source]
    by (auto simp: double_reverse_canonical_source_def split: if_splits)
qed

definition rev10_f_left_birth :: "nat list \<Rightarrow> nat" where
  "rev10_f_left_birth source =
    (if double_reverse_reverse_out (double_reverse_four_port_row source 0 0) = 1
     then 1 else 0)"

lemma rev10_f_left_birth_from_source_head:
  assumes decimal: "list_all (\<lambda>d. d < 10) source" and nonempty: "source \<noteq> []"
  shows "rev10_f_left_birth source = threshold5_digit ((2 * hd source) mod 10)"
proof -
  note pass = double_reverse_four_port_two_pass_stencil[OF decimal, of 0]
  show ?thesis using pass nonempty
    by (cases source; simp add: rev10_f_left_birth_def double_reverse_four_port_row_def
        double_reverse_forward_pass.simps threshold5_digit_def Let_def split: prod.splits if_splits)
qed

theorem rev10_f_left_birth_matches_source_phase:
  assumes canonical: "double_reverse_canonical_source source"
    and long: "4 \<le> length source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
  shows "rev10_f_left_birth source =
    double_reverse_left_birth (double_reverse_border_phase (double_reverse_word_border source))"
proof -
  have decimal: "list_all (\<lambda>d. d < 10) source" and nonempty: "source \<noteq> []"
    using canonical by (auto simp: double_reverse_canonical_source_def)
  obtain a b interior y z where shape: "source = [a,b] @ interior @ [y,z]"
    by (rule double_reverse_word_four_split[OF long]) blast
  have edge: "(a,b,y,z) \<in> double_reverse_closed_border"
    using border shape by (simp add: double_reverse_word_border_def)
  show ?thesis using rev10_f_left_birth_from_source_head[OF decimal nonempty] edge
    by (auto simp: shape double_reverse_word_border_def double_reverse_closed_border_def
        double_reverse_border_phase_def double_reverse_left_birth_def threshold5_digit_def)
qed

lemma rev10_f_head_alternates:
  assumes canonical: "double_reverse_canonical_source source"
    and long: "4 \<le> length source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
  shows "hd (rev10_f_word source) = (if hd source = 1 then 4 else 1)"
proof -
  obtain a b interior y z where shape: "source = [a,b] @ interior @ [y,z]"
    by (rule double_reverse_word_four_split[OF long]) blast
  have edge: "(a,b,y,z) \<in> double_reverse_closed_border"
    using border shape by (simp add: double_reverse_word_border_def)
  have decimal: "list_all (\<lambda>d. d < 10) source" and nonempty: "source \<noteq> []"
    using canonical by (auto simp: double_reverse_canonical_source_def)
  note left = rev10_f_left_birth_from_source_head[OF decimal nonempty]
  note word = rev10_f_word_stencil[OF canonical]
  show ?thesis using edge left word
    by (auto simp: shape double_reverse_closed_border_def rev10_f_left_birth_def
        double_reverse_t2_digit_def threshold5_digit_def split: if_splits)
qed

theorem rev10_two_f_left_births_from_source:
  assumes canonical: "double_reverse_canonical_source source"
    and long: "4 \<le> length source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
  shows "rev10_f_left_birth source + rev10_f_left_birth (rev10_f_word source) = 1"
proof -
  have mid: "double_reverse_canonical_source (rev10_f_word source)"
    by (rule rev10_f_word_canonical_from_border[OF canonical long border])
  have src_decimal: "list_all (\<lambda>d. d < 10) source" and src_nonempty: "source \<noteq> []"
    using canonical by (auto simp: double_reverse_canonical_source_def)
  have mid_decimal: "list_all (\<lambda>d. d < 10) (rev10_f_word source)"
    and mid_nonempty: "rev10_f_word source \<noteq> []"
    using mid by (auto simp: double_reverse_canonical_source_def)
  note left0 = rev10_f_left_birth_from_source_head[OF src_decimal src_nonempty]
  note left1 = rev10_f_left_birth_from_source_head[OF mid_decimal mid_nonempty]
  note head = rev10_f_head_alternates[OF canonical long border]
  obtain a b interior y z where shape: "source = [a,b] @ interior @ [y,z]"
    by (rule double_reverse_word_four_split[OF long]) blast
  have edge: "(a,b,y,z) \<in> double_reverse_closed_border"
    using border shape by (simp add: double_reverse_word_border_def)
  show ?thesis using left0 left1 head edge
    by (auto simp: shape double_reverse_closed_border_def threshold5_digit_def)
qed

theorem rev10_f_interior_selected:
  assumes canonical: "double_reverse_canonical_source (prefix @ [a,b,c] @ suffix)"
  shows "rev10_f_word (prefix @ [a,b,c] @ suffix) !
      (length prefix + 1 + rev10_f_left_birth (prefix @ [a,b,c] @ suffix)) =
    double_reverse_t2_digit a b c"
proof -
  let ?source = "prefix @ [a,b,c] @ suffix"
  let ?core = "double_reverse_four_port_t2_stencil_word 0 ?source"
  have bound: "length prefix + 1 < length ?core"
    by (simp add: double_reverse_t2_stencil_word_length)
  have selected: "?core ! (length prefix + 1) = double_reverse_t2_digit a b c"
    by (rule double_reverse_t2_stencil_word_selected)
  show ?thesis using rev10_f_word_stencil[OF canonical] selected bound
    by (cases "double_reverse_reverse_out (double_reverse_four_port_row ?source 0 0) = 1";
        simp add: rev10_f_left_birth_def nth_append)
qed

lemma rev10_f_interior_selected_at:
  assumes canonical: "double_reverse_canonical_source source"
    and positive: "0 < i" and bound: "Suc i < length source"
  shows "rev10_f_word source ! (i + rev10_f_left_birth source) =
    double_reverse_t2_digit (source ! (i - 1)) (source ! i) (source ! Suc i)"
proof -
  let ?prefix = "take (i - 1) source"
  let ?suffix = "drop (Suc (Suc i)) source"
  have ibound: "i < length source" using bound by arith
  have previous: "i - 1 < length source" using positive ibound by arith
  have take1: "take i source = ?prefix @ [source ! (i - 1)]"
    using take_Suc_conv_app_nth[OF previous] positive by simp
  have take2: "take (Suc i) source = ?prefix @ [source ! (i - 1), source ! i]"
    using take_Suc_conv_app_nth[OF ibound] take1 by simp
  have split: "source = ?prefix @ [source ! (i - 1), source ! i, source ! Suc i] @ ?suffix"
    using id_take_nth_drop[OF bound] take2 by simp
  have prefix_length: "length ?prefix + 1 = i" using positive ibound by simp
  have canonical': "double_reverse_canonical_source
      (?prefix @ [source ! (i - 1), source ! i, source ! Suc i] @ ?suffix)"
    using canonical split by simp
  show ?thesis using rev10_f_interior_selected[OF canonical'] split prefix_length by simp
qed

lemma rev10_f_word_not_shorter:
  assumes canonical: "double_reverse_canonical_source source"
  shows "length source \<le> length (rev10_f_word source)"
  using rev10_f_word_stencil[OF canonical]
  by (auto simp: double_reverse_t2_stencil_word_length split: if_splits)

theorem rev10_two_f_interior_physical:
  assumes canonical: "double_reverse_canonical_source source"
    and long: "4 \<le> length source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
    and inside: "2 \<le> i" "i + 2 < length source"
  shows "rev10_f_word (rev10_f_word source) !
      (i + rev10_f_left_birth source + rev10_f_left_birth (rev10_f_word source)) =
    double_reverse_t2_digit
      (double_reverse_t2_digit (source ! (i - 2)) (source ! (i - 1)) (source ! i))
      (double_reverse_t2_digit (source ! (i - 1)) (source ! i) (source ! Suc i))
      (double_reverse_t2_digit (source ! i) (source ! Suc i) (source ! (i + 2)))"
proof -
  let ?middle = "rev10_f_word source"
  let ?left = "rev10_f_left_birth source"
  have mid_canonical: "double_reverse_canonical_source ?middle"
    by (rule rev10_f_word_canonical_from_border[OF canonical long border])
  have mid_length: "length source \<le> length ?middle"
    by (rule rev10_f_word_not_shorter[OF canonical])
  have two: "(2::nat) = Suc (Suc 0)" by simp
  have left: "?middle ! ((i - 1) + ?left) =
      double_reverse_t2_digit (source ! (i - 2)) (source ! (i - 1)) (source ! i)"
    using rev10_f_interior_selected_at[OF canonical, of "i - 1"] inside
    by (simp only: two; simp)
  have center: "?middle ! (i + ?left) =
      double_reverse_t2_digit (source ! (i - 1)) (source ! i) (source ! Suc i)"
    using rev10_f_interior_selected_at[OF canonical, of i] inside by simp
  have right: "?middle ! (Suc i + ?left) =
      double_reverse_t2_digit (source ! i) (source ! Suc i) (source ! (i + 2))"
    using rev10_f_interior_selected_at[OF canonical, of "Suc i"] inside by simp
  have positive: "0 < i + ?left" using inside by simp
  have bound: "Suc (i + ?left) < length ?middle"
    using inside mid_length by (simp add: rev10_f_left_birth_def; arith)
  note selected = rev10_f_interior_selected_at[OF mid_canonical positive bound]
  have index: "i + ?left - 1 = (i - 1) + ?left" using inside by arith
  show ?thesis using selected left center right index by simp
qed

corollary rev10_two_f_source_phase_selected:
  assumes canonical: "double_reverse_canonical_source source"
    and long: "4 \<le> length source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
    and inside: "2 \<le> i" "i + 2 < length source"
  shows "rev10_f_word (rev10_f_word source) !
      (i + fst (double_reverse_closed_border_growth_trace 2
        (double_reverse_border_phase (double_reverse_word_border source)))) =
    double_reverse_t2_digit
      (double_reverse_t2_digit (source ! (i - 2)) (source ! (i - 1)) (source ! i))
      (double_reverse_t2_digit (source ! (i - 1)) (source ! i) (source ! Suc i))
      (double_reverse_t2_digit (source ! i) (source ! Suc i) (source ! (i + 2)))"
proof -
  have phase: "double_reverse_border_phase (double_reverse_word_border source) < 4"
    by (cases "double_reverse_word_border source")
      (auto simp: double_reverse_border_phase_def split: prod.splits if_splits)
  have trace: "double_reverse_closed_border_growth_trace 2
      (double_reverse_border_phase (double_reverse_word_border source)) = (1,1)"
    using double_reverse_closed_border_growth_trace_even[OF phase, of 1] by simp
  note births = rev10_two_f_left_births_from_source[OF canonical long border]
  show ?thesis using rev10_two_f_interior_physical[OF canonical long border inside] births trace
    by (simp add: add.assoc)
qed

ML \<open>
  val checked = @{thms rev10_f_word_canonical_from_border
    rev10_f_left_birth_matches_source_phase rev10_two_f_source_phase_selected};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "interior uses an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "interior skips proofs" else ();
\<close>


definition rev10_gate_pair :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "rev10_gate_pair s d =
    (let x = 2 * (s mod 5) + d div 5
     in (d mod 5 + 5 * (x div 5), 2 * (x mod 5) + s div 5))"

lemma rev10_gate_pair_bounds:
  assumes "s < 10" "d < 10"
  shows "fst (rev10_gate_pair s d) < 10" "snd (rev10_gate_pair s d) < 10"
proof -
  have low: "d mod 5 < 5" and inlet: "s mod 5 < 5" by simp_all
  have high: "d div 5 < 2" using assms(2) by (simp add: div_less_iff_less_mult)
  have carry: "s div 5 < 2" using assms(1) by (simp add: div_less_iff_less_mult)
  have x: "2 * (s mod 5) + d div 5 < 10" using inlet high by arith
  have sum: "(2 * (s mod 5) + d div 5) div 5 < 2"
    using x by (simp add: div_less_iff_less_mult)
  have residue: "(2 * (s mod 5) + d div 5) mod 5 < 5" by simp
  show "fst (rev10_gate_pair s d) < 10" using low sum
    by (simp add: rev10_gate_pair_def Let_def; arith)
  show "snd (rev10_gate_pair s d) < 10" using residue carry
    by (simp add: rev10_gate_pair_def Let_def; arith)
qed

lemma rev10_gate_pair_ports:
  "fst (rev10_gate_pair s d) mod 5 = d mod 5"
  "fst (rev10_gate_pair s d) div 5 = (2 * (s mod 5) + d div 5) div 5"
  by (simp_all add: rev10_gate_pair_def Let_def mult.commute add.commute)

lemma rev10_gate_pair_out:
  "snd (rev10_gate_pair s d) = 2 * ((2 * (s mod 5) + d div 5) mod 5) + s div 5"
  by (simp add: rev10_gate_pair_def Let_def)

lemma rev10_gate_digit_high:
  fixes d :: nat
  assumes "d < 10"
  shows "d div 5 = (if 5 \<le> d then 1 else 0)"
proof -
  have bound: "d div 5 < 2" using assms by (simp add: div_less_iff_less_mult)
  have zero: "d div 5 = 0 \<longleftrightarrow> d < 5" by (simp add: div_eq_0_iff)
  show ?thesis using bound zero by (cases "5 \<le> d") auto
qed

lemma rev10_gate_small_sum:
  fixes a b :: nat
  assumes "a < 5" "b < 2"
  shows "2*a+b < 10"
  using assms by arith

lemma rev10_gate_rebase_four:
  fixes x q r d h :: nat
  assumes "x = q * 5 + r"
  shows "4*x + 2*d + h = (2 * (2*r+d) + h) + (2*q) * 10"
  using assms by arith

lemma rev10_gate_rebase_two:
  fixes x q r h :: nat
  assumes "x = q * 5 + r"
  shows "2*x + h = (2*r+h) + q * 10"
  using assms by arith

lemma rev10_gate_stencil_arithmetic:
  assumes "a < 10" "b < 10" "c < 10"
  shows "2 * ((2 * (b mod 5) + c div 5) mod 5) +
       (2 * (a mod 5) + b div 5) div 5 = double_reverse_t2_digit c b a"
proof -
  note hb = rev10_gate_digit_high[OF assms(2)]
  note hc = rev10_gate_digit_high[OF assms(3)]
  let ?x = "2 * (a mod 5) + b div 5"
  let ?y = "2 * (b mod 5) + c div 5"
  let ?h = "?x div 5"
  have b_high: "b div 5 < 2" using assms(2) by (simp add: div_less_iff_less_mult)
  have ap: "a mod 5 < 5" by simp
  have small: "?x < 10" by (rule rev10_gate_small_sum[OF ap b_high])
  have h: "?h < 2" using small by (simp add: div_less_iff_less_mult)
  have res: "(2 * a + b div 5) mod 10 = ?x"
  proof -
    have split: "2 * a + b div 5 = ?x + (a div 5) * 10"
      using div_mult_mod_eq[of a 5] by arith
    show ?thesis by (simp only: split mod_mult_self1 mod_less[OF small])
  qed
  have carry: "?h = (if (2 * a + b div 5) mod 10 \<ge> 5 then 1 else 0)"
    by (simp only: res rev10_gate_digit_high[OF small])
  have output_formula: "(4*b + 2*(c div 5) + ?h) mod 10 = 2 * (?y mod 5) + ?h"
  proof -
    have lhs: "4*b + 2*(c div 5) + ?h = (2 * ?y + ?h) + (2 * (b div 5)) * 10"
      by (rule rev10_gate_rebase_four[OF div_mult_mod_eq[symmetric]])
    have rhs: "2 * ?y + ?h = (2 * (?y mod 5) + ?h) + (?y div 5) * 10"
      by (rule rev10_gate_rebase_two[OF div_mult_mod_eq[symmetric]])
    have yp: "?y mod 5 < 5" by simp
    have bound: "2 * (?y mod 5) + ?h < 10" by (rule rev10_gate_small_sum[OF yp h])
    show ?thesis by (simp only: lhs mod_mult_self1 rhs mod_less[OF bound])
  qed
  have h_explicit: "(2 * (a mod 5) + (if 5 \<le> b then 1 else 0)) div 5 =
      (if (2 * a + (if 5 \<le> b then 1 else 0)) mod 10 \<ge> 5 then 1 else 0)"
    using carry by (simp only: hb)
  show ?thesis using output_formula
    by (simp only: double_reverse_t2_digit_def hb hc h_explicit)
qed

lemma rev10_gate_pair_local:
  assumes "a < 10" "b < 10" "c < 10"
  shows "snd (rev10_gate_pair
      (fst (rev10_gate_pair (fst (rev10_gate_pair s a)) b)) c) =
    double_reverse_t2_digit c b a"
proof -
  let ?sa = "fst (rev10_gate_pair s a)"
  let ?sb = "fst (rev10_gate_pair ?sa b)"
  have output_formula: "snd (rev10_gate_pair ?sb c) =
    2 * ((2 * (b mod 5) + c div 5) mod 5) +
      (2 * (a mod 5) + b div 5) div 5"
    by (simp only: rev10_gate_pair_out rev10_gate_pair_ports)
  show ?thesis using output_formula rev10_gate_stencil_arithmetic[OF assms] by simp
qed

definition rev10_pair_chain :: "(nat \<times> nat) \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<times> nat" where
  "rev10_pair_chain s d =
    (let lo = rev10_gate_pair (fst s) d;
         hi = rev10_gate_pair (snd s) (snd lo)
     in ((fst lo, fst hi), snd hi))"

definition rev10_receiving_state :: "nat list \<Rightarrow> nat \<times> nat" where
  "rev10_receiving_state digits = foldl (\<lambda>s d. fst (rev10_pair_chain s d)) (0,0) digits"

definition rev10_receiving_digit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rev10_receiving_digit a b c d e =
    snd (rev10_pair_chain (rev10_receiving_state [a,b,c,d]) e)"

lemma rev10_pair_chain_local:
  assumes "a < 10" "b < 10" "c < 10" "d < 10" "e < 10"
  shows "rev10_receiving_digit a b c d e =
    double_reverse_t2_digit
      (double_reverse_t2_digit e d c)
      (double_reverse_t2_digit d c b)
      (double_reverse_t2_digit c b a)"
proof -
  let ?h = "snd (rev10_receiving_state [a,b])"
  let ?a = "double_reverse_t2_digit c b a"
  let ?b = "double_reverse_t2_digit d c b"
  let ?c = "double_reverse_t2_digit e d c"
  have abc: "?a < 10" "?b < 10" "?c < 10"
    by (simp_all add: double_reverse_t2_output_bounded)
  have split: "rev10_receiving_digit a b c d e =
      snd (rev10_gate_pair
        (fst (rev10_gate_pair (fst (rev10_gate_pair ?h ?a)) ?b)) ?c)"
    using rev10_gate_pair_local[OF assms(1,2,3), of 0]
      rev10_gate_pair_local[OF assms(2,3,4), of "fst (rev10_gate_pair 0 a)"]
      rev10_gate_pair_local[OF assms(3,4,5), of "fst (rev10_gate_pair (fst (rev10_gate_pair 0 a)) b)"]
    unfolding rev10_receiving_digit_def rev10_receiving_state_def
      rev10_pair_chain_def
    by (simp only: foldl_Cons foldl_Nil fst_conv snd_conv Let_def)
  show ?thesis using split rev10_gate_pair_local[OF abc, of ?h] by simp
qed

definition rev10_response_ids :: "nat list" where
  "rev10_response_ids = [0,1,7,0,8,0,8,7,1,8,14,15,19,14,20,14,20,19,15,20,27,25,2,27,0,27,0,2,25,0,8,9,13,8,14,8,14,13,9,14,20,21,26,20,27,20,27,26,21,27,4,5,10,4,11,4,11,10,5,11,17,18,22,17,23,17,23,22,18,23,30,28,6,30,4,30,4,6,28,4,11,12,16,11,17,11,17,16,12,17,23,24,29,23,30,23,30,29,24,30]"

definition rev10_response_values :: "nat list" where
  "rev10_response_values = [0,2,8,0,11,13,19,20,22,24,31,33,35,42,44,46,53,55,57,64,66,68,75,77,79,80,86,88,91,97,99]"

definition rev10_response_decode :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rev10_response_decode value half = (if half = 0 then value div 10 else value mod 10)"

definition rev10_receiving_byte :: "(nat \<times> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "rev10_receiving_byte s d =
    rev10_response_decode (rev10_response_values ! (rev10_response_ids ! (fst s + 10 * snd s))) (d div 5)"

lemma rev10_pair_chain_digit_high:
  "snd (rev10_pair_chain s d) = snd (rev10_pair_chain s (5 * (d div 5)))"
  by (simp add: rev10_pair_chain_def rev10_gate_pair_out Let_def)

lemma rev10_receiving_ids_admitted:
  "length rev10_response_ids = 100 \<and> length rev10_response_values = 31 \<and>
    list_all (\<lambda>id. id < 31 \<and> id \<noteq> 3) rev10_response_ids"
  by code_simp

lemma rev10_receiving_bank_checked:
  "list_all (\<lambda>index. list_all (\<lambda>b.
    rev10_response_decode (rev10_response_values ! (rev10_response_ids ! index)) b =
      snd (rev10_pair_chain (index mod 10, index div 10) (5*b))) [0..<2]) [0..<100]"
  by code_simp

lemma rev10_receiving_bank_exact:
  assumes "fst s < 10" "snd s < 10" "d < 10"
  shows "rev10_receiving_byte s d = snd (rev10_pair_chain s d)"
proof -
  let ?index = "fst s + 10 * snd s"
  let ?b = "d div 5"
  have index: "?index < 100" using assms by arith
  have high: "?b < 2" using assms by (simp add: div_less_iff_less_mult)
  have low: "?index mod 10 = fst s" using assms by simp
  have upper: "?index div 10 = snd s"
    using assms by (simp add: add.commute mult.commute)
  have exact: "rev10_response_decode (rev10_response_values ! (rev10_response_ids ! ?index)) ?b =
      snd (rev10_pair_chain (?index mod 10, ?index div 10) (5*?b))"
    using rev10_receiving_bank_checked index high by (simp add: list_all_iff)
  then show ?thesis unfolding rev10_receiving_byte_def
    by (simp only: low upper prod.collapse rev10_pair_chain_digit_high[symmetric])
qed

lemma rev10_pair_chain_bounds:
  assumes "fst s < 10" "snd s < 10" "d < 10"
  shows "fst (fst (rev10_pair_chain s d)) < 10"
    and "snd (fst (rev10_pair_chain s d)) < 10"
  using rev10_gate_pair_bounds[OF assms(1,3)]
    rev10_gate_pair_bounds[OF assms(2) rev10_gate_pair_bounds(2)[OF assms(1,3)]]
  by (simp_all add: rev10_pair_chain_def Let_def)

lemma rev10_pair_fold_bounds:
  assumes "list_all (\<lambda>d. d < 10) digits" "fst s < 10" "snd s < 10"
  shows "fst (foldl (\<lambda>s d. fst (rev10_pair_chain s d)) s digits) < 10 \<and>
    snd (foldl (\<lambda>s d. fst (rev10_pair_chain s d)) s digits) < 10"
  using assms
proof (induction digits arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons d digits)
  have d: "d < 10" and rest: "list_all (\<lambda>d. d<10) digits"
    using Cons.prems(1) by simp_all
  note bounds = rev10_pair_chain_bounds[OF Cons.prems(2,3) d]
  show ?case
    using Cons.IH[OF rest bounds] by (simp only: foldl_Cons)
qed

lemma rev10_receiving_window_exact:
  assumes "a < 10" "b < 10" "c < 10" "d < 10" "e < 10"
  shows "rev10_receiving_byte (rev10_receiving_state [a,b,c,d]) e =
    double_reverse_t2_digit
      (double_reverse_t2_digit e d c)
      (double_reverse_t2_digit d c b)
      (double_reverse_t2_digit c b a)"
proof -
  have bounds: "fst (rev10_receiving_state [a,b,c,d]) < 10 \<and>
    snd (rev10_receiving_state [a,b,c,d]) < 10"
    unfolding rev10_receiving_state_def
    by (rule rev10_pair_fold_bounds) (use assms in simp_all)
  have exact: "rev10_receiving_byte (rev10_receiving_state [a,b,c,d]) e =
    rev10_receiving_digit a b c d e"
    using assms(5) bounds by (simp add: rev10_receiving_digit_def rev10_receiving_bank_exact)
  then show ?thesis using rev10_pair_chain_local[OF assms] by simp
qed

lemma rev10_same_digit_does_not_bind_outgoing_seam:
  "rev10_receiving_byte (0,0) 0 = rev10_receiving_byte (3,0) 0"
  "fst (rev10_pair_chain (0,0) 0) = (0,0)"
  "fst (rev10_pair_chain (3,0) 0) = (5,2)"
  by code_simp+

definition rev10_receive_source_digit :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "rev10_receive_source_digit source i =
    rev10_receiving_byte
      (rev10_receiving_state [source ! (i+2), source ! (i+1), source ! i, source ! (i-1)])
      (source ! (i-2))"

theorem rev10_receiving_selects_physical_digit:
  assumes canonical: "double_reverse_canonical_source source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
    and inside: "2 \<le> i" "i + 2 < length source"
  shows "rev10_receive_source_digit source i =
    rev10_f_word (rev10_f_word source) !
      (i + fst (double_reverse_closed_border_growth_trace 2
        (double_reverse_border_phase (double_reverse_word_border source))))"
    and "double_reverse_msf_value (rev10_f_word (rev10_f_word source)) =
      double_reverse_T_run 4 (double_reverse_msf_value source)"
proof -
  have long: "4 \<le> length source" using inside by arith
  have decimal: "list_all (\<lambda>d. d < 10) source"
    using canonical by (simp add: double_reverse_canonical_source_def)
  have cell: "source ! j < 10" if "j < length source" for j
    using decimal nth_mem[OF that] by (simp add: list_all_iff)
  have bounds: "source ! (i+2) < 10" "source ! (i+1) < 10" "source ! i < 10"
      "source ! (i-1) < 10" "source ! (i-2) < 10"
    by (rule cell; use inside in arith)+
  show "rev10_receive_source_digit source i =
    rev10_f_word (rev10_f_word source) !
      (i + fst (double_reverse_closed_border_growth_trace 2
        (double_reverse_border_phase (double_reverse_word_border source))))"
    using rev10_receiving_window_exact[OF bounds]
      rev10_two_f_source_phase_selected[OF canonical long border inside]
    by (simp add: rev10_receive_source_digit_def)
  have mid: "double_reverse_canonical_source (rev10_f_word source)"
    by (rule rev10_f_word_canonical_from_border[OF canonical long border])
  have numeric: "double_reverse_msf_value (rev10_f_word word) =
      double_reverse_T_run 2 (double_reverse_msf_value word)"
    if "double_reverse_canonical_source word" for word
    unfolding rev10_f_word_def by (rule double_reverse_four_port_closed_word_numeric_t2[OF that])
  have four: "(4::nat) = 2+2" by simp
  show "double_reverse_msf_value (rev10_f_word (rev10_f_word source)) =
      double_reverse_T_run 4 (double_reverse_msf_value source)"
    by (simp only: numeric[OF mid] numeric[OF canonical] four double_reverse_T_run_source_root_square)
qed

theorem rev10_receiving_source_window_cells:
  assumes inside: "2 \<le> i" "i+2 < length source"
    and part: "double_reverse_source_slp_word middle =
      take (double_reverse_source_window_middle_length source (int i - 2) 5)
        (drop (double_reverse_source_window_first (int i - 2)) source)"
    and index: "k < 5"
  shows "double_reverse_source_slp_word
      (double_reverse_source_window_slp source (int i - 2) 5 middle) ! k =
    source ! (i-2+k)"
proof -
  have start: "int i - 2 = int (i-2)"
    using inside(1) by (simp add: of_nat_diff)
  have bound: "i-2+k < length source" using inside index by arith
  have window:
    "double_reverse_zero_extended_source_window source (int (i-2)) 5 ! k =
      source ! (i-2+k)"
    unfolding double_reverse_zero_extended_source_window_nth[OF index]
    using bound by (simp flip: of_nat_add)
  have "double_reverse_source_slp_word
      (double_reverse_source_window_slp source (int i - 2) 5 middle) ! k =
      double_reverse_zero_extended_source_window source (int i - 2) 5 ! k"
    by (rule arg_cong[OF double_reverse_source_window_slp_exact[OF part]])
  also have "\<dots> = source ! (i-2+k)" by (subst start) (rule window)
  finally show ?thesis .
qed

lemma rev10_pair_chain_second_carry:
  "snd (fst (rev10_pair_chain
      (fst (rev10_pair_chain (fst (rev10_pair_chain s a)) b)) c)) div 5 =
    (2 * (snd (rev10_gate_pair
         (fst (rev10_gate_pair (fst s) a)) b) mod 5) +
      snd (rev10_gate_pair
        (fst (rev10_gate_pair (fst (rev10_gate_pair (fst s) a)) b)) c) div 5) div 5"
  by (simp only: rev10_pair_chain_def Let_def fst_conv snd_conv rev10_gate_pair_ports)

definition rev10_inward_carry :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "rev10_inward_carry before d =
    snd (fst (rev10_pair_chain (rev10_receiving_state before) d)) div 5"

lemma rev10_inward_carry_from_first_pair:
  assumes "b < 10" "c < 10" "d < 10" "e < 10"
  shows "rev10_inward_carry [a,b,c,d] e =
    (2 * (double_reverse_t2_digit d c b mod 5) +
      double_reverse_t2_digit e d c div 5) div 5"
proof -
  let ?s = "rev10_receiving_state [a,b]"
  let ?a = "rev10_receiving_state [a]"
  have s: "fst ?s = fst (rev10_gate_pair (fst ?a) b)"
    by (simp add: rev10_receiving_state_def rev10_pair_chain_def Let_def)
  have state: "rev10_receiving_state [a,b,c,d] =
      fst (rev10_pair_chain (fst (rev10_pair_chain ?s c)) d)"
    by (simp add: rev10_receiving_state_def)
  show ?thesis unfolding rev10_inward_carry_def state
    by (simp only: rev10_pair_chain_second_carry s
        rev10_gate_pair_local[OF assms(1,2,3)]
        rev10_gate_pair_local[OF assms(2,3,4)])
qed

text \<open>The two observed apertures agree through the cut and differ just
inward of it. The outgoing carry already separates the observations; the
selected digit one four-tick block later separates them as well.\<close>

lemma rev10_cut415_correlated_witness:
  "(rev10_inward_carry [3,2,7,0] 9,
    rev10_receiving_byte (rev10_receiving_state [3,3,2,7]) 0) = (1,7)"
  "(rev10_inward_carry [3,2,7,8] 3,
    rev10_receiving_byte (rev10_receiving_state [3,3,2,7]) 8) = (0,5)"
  by code_simp+

lemma rev10_equal_receiving_responses:
  assumes "d < 10"
    and equal: "rev10_receiving_byte state 0 = rev10_receiving_byte state 5"
  shows "rev10_receiving_byte state d = rev10_receiving_byte state 0"
proof -
  have half: "d div 5 = 0 \<or> d div 5 = 1"
    using rev10_gate_digit_high[OF assms(1)] by (simp split: if_splits)
  then show ?thesis
    using equal by (auto simp add: rev10_receiving_byte_def)
qed

lemma rev10_cut415_four_cell_aperture:
  assumes "d<10"
  shows "rev10_receiving_byte (rev10_receiving_state [5,0,8,5]) d = 6"
proof -
  have responses: "rev10_receiving_byte (rev10_receiving_state [5,0,8,5]) 0 = 6"
    "rev10_receiving_byte (rev10_receiving_state [5,0,8,5]) 5 = 6"
    by code_simp+
  show ?thesis using rev10_equal_receiving_responses[OF assms, of "rev10_receiving_state [5,0,8,5]"]
    responses by simp
qed

theorem rev10_cut415_physical_four_cell_response:
  assumes canonical: "double_reverse_canonical_source source"
    and border: "double_reverse_word_border source \<in> double_reverse_closed_border"
    and inside: "2\<le>i" "i+2<length source"
    and cells: "[source ! (i+2), source ! (i+1), source ! i, source ! (i-1)] = [5,0,8,5]"
  shows "rev10_f_word (rev10_f_word source) !
      (i + fst (double_reverse_closed_border_growth_trace 2
        (double_reverse_border_phase (double_reverse_word_border source)))) = 6"
proof -
  have decimal: "list_all (\<lambda>d. d<10) source"
    using canonical by (simp add: double_reverse_canonical_source_def)
  have index: "i-2<length source" using inside by arith
  have fifth: "source ! (i-2)<10" using decimal nth_mem[OF index] by (simp add: list_all_iff)
  have "rev10_receive_source_digit source i=6"
    unfolding rev10_receive_source_digit_def cells
    by (rule rev10_cut415_four_cell_aperture[OF fifth])
  then show ?thesis using rev10_receiving_selects_physical_digit(1)[OF canonical border inside] by simp
qed

lemma rev10_adjacent_aperture_refusals:
  "rev10_receiving_byte (rev10_receiving_state [0,8,5,2]) 4 = 7"
  "rev10_receiving_byte (rev10_receiving_state [2,8,5,2]) 4 = 6"
  "rev10_receiving_byte (rev10_receiving_state [0,0,5,2]) 4 = 2"
  "rev10_receiving_byte (rev10_receiving_state [0,8,0,2]) 4 = 6"
  "rev10_receiving_byte (rev10_receiving_state [0,8,5,0]) 4 = 5"
  "rev10_receiving_byte (rev10_receiving_state [0,8,5,2]) 5 = 5"
  by code_simp+

lemma rev10_stencil_drops_left_collar:
  "drop (Suc (length prefix)) (double_reverse_four_port_t2_stencil_word previous
     (prefix @ collar # suffix)) =
   double_reverse_four_port_t2_stencil_word collar suffix"
  by (induction prefix arbitrary: previous) simp_all

theorem rev10_physical_collared_suffix_step:
  assumes "double_reverse_canonical_source (prefix @ collar # suffix)"
  defines "source \<equiv> prefix @ collar # suffix"
  shows "drop (Suc (length prefix) +
     (if double_reverse_reverse_out (double_reverse_four_port_row source 0 0) = 1
      then 1 else 0)) (rev10_f_word source) =
    double_reverse_four_port_t2_stencil_word collar suffix @
    (if double_reverse_forward_out (double_reverse_four_port_row source 0 0) = 1
     then [2] else [])"
  using rev10_f_word_stencil[of source] assms
  by (simp add: rev10_stencil_drops_left_collar double_reverse_t2_stencil_word_length)

lemma rev10_aperture_earliest_residue:
  fixes halo width jumps :: nat
  shows "(halo - jumps \<le> width + 2 * jumps) =
    ((halo + 2 - width) div 3 \<le> jumps)"
proof -
  have division: "((halo + 2 - width) div 3 \<le> jumps) =
      (halo + 2 - width < Suc jumps * 3)"
    using div_less_iff_less_mult[of 3 "halo + 2 - width" "Suc jumps"]
    by (simp add: less_Suc_eq_le)
  have next_width: "Suc jumps * 3 = Suc (2 + 3 * jumps)" by arith
  show ?thesis unfolding division next_width less_Suc_eq_le le_diff_conv by arith
qed

ML \<open>
  val checked = @{thms rev10_receiving_selects_physical_digit
    rev10_same_digit_does_not_bind_outgoing_seam rev10_receiving_ids_admitted
    rev10_receiving_source_window_cells rev10_inward_carry_from_first_pair
    rev10_cut415_correlated_witness rev10_equal_receiving_responses
    rev10_cut415_physical_four_cell_response
    rev10_adjacent_aperture_refusals rev10_physical_collared_suffix_step
    rev10_aperture_earliest_residue};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "rev10 receiving digit uses an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "rev10 receiving digit skips proofs" else ();
\<close>

end
