theory Reverse_Q19_EQ_Selected_Digit
  imports Reverse_Native_Slab_Core
    Reverse_196_Publisher_Refinement
begin

theorem q19_eq_first_physical_cell:
  assumes valid: "valid_pair (before @ [9, 9, 9] @ after)"
    and low: "carry_out False (before @ [9]) = c"
    and high: "carry_out False (rev (9 # after)) = c"
  shows "step (before @ [9, 9, 9] @ after) ! (length before + 1) =
    (if c then 0 else 18)"
proof -
  let ?source = "before @ [9, 9, 9] @ after"
  let ?prefix = "before @ [9]"
  let ?suffix = "9 # after"
  have bounded: "\<forall>x\<in>set ?source. x < 19"
  proof
    fix x assume "x \<in> set ?source"
    then have "x \<le> 18" using valid by (auto simp: valid_pair_def)
    then show "x < 19" by arith
  qed
  have prefix: "\<forall>x\<in>set ?prefix. x < 19" using bounded by auto
  have suffix: "\<forall>x\<in>set ?suffix. x < 19" using bounded by auto
  have cell: "(9::nat) < 19" by simp
  have through: "carry_apply (domain 9) c = c"
    by (cases c; simp add: domain_def)
  have selected:
    "reverse_emit (reverse_left_fold ?prefix) 9 (reverse_right_fold ?suffix) =
      (if c then 0 else 18)"
  proof (cases "carry_out False ?source")
    case True
    have emitted: "reverse_emit (reverse_left_fold ?prefix) 9 (reverse_right_fold ?suffix) =
      growth_pair_step 9 (last ?prefix) (carry_bit (carry_out False ?prefix))
        (carry_bit (carry_apply (domain 9) (carry_out False (rev ?suffix))))"
      by (rule reverse_emit_growth_interior[OF prefix suffix cell _])
        (use True in \<open>simp_all add: carry_out_append carry_out_def\<close>)
    show ?thesis using emitted low high through
      by (cases c; simp add: growth_pair_step_def carry_bit_def)
  next
    case False
    have emitted: "reverse_emit (reverse_left_fold ?prefix) 9 (reverse_right_fold ?suffix) =
      mirror_pair_step 9 (carry_bit (carry_out False ?prefix))
        (carry_bit (carry_out False (rev ?suffix)))"
      by (rule reverse_emit_no_growth_cell[OF prefix suffix cell])
        (use False in \<open>simp add: carry_out_append carry_out_def\<close>)
    show ?thesis using emitted low high
      by (cases c; simp add: mirror_pair_step_def carry_bit_def)
  qed
  show ?thesis using slab_core_physical_scan[OF valid, of "length before + 1"] selected
    by (simp add: nth_append take_append drop_append)
qed

theorem q19_eq_first_physical_at:
  assumes valid: "valid_pair source" and positive: "0 < i"
    and bound: "Suc i < length source"
    and cell: "source ! (i - 1) = 9" "source ! i = 9" "source ! Suc i = 9"
    and low: "carry_out False (take i source) = c"
    and high: "carry_out False (rev (drop (Suc i) source)) = c"
  shows "step source ! i = (if c then 0 else 18)"
proof -
  let ?before = "take (i - 1) source"
  let ?after = "drop (Suc (Suc i)) source"
  have ibound: "i < length source" using bound by arith
  have prior: "i - 1 < length source" using positive ibound by arith
  have take1: "take i source = ?before @ [source ! (i - 1)]"
    using take_Suc_conv_app_nth[OF prior] positive by simp
  have take2: "take (Suc i) source = ?before @ [source ! (i - 1), source ! i]"
    using take_Suc_conv_app_nth[OF ibound] take1 by simp
  have split: "source = ?before @ [9, 9, 9] @ ?after"
    using id_take_nth_drop[OF bound] take2 cell by simp
  have len: "length ?before + 1 = i" using positive ibound by simp
  have valid': "valid_pair (?before @ [9, 9, 9] @ ?after)"
    using valid split by simp
  have low': "carry_out False (?before @ [9]) = c" using low take1 cell by simp
  have dropped: "drop (Suc i) source = 9 # ?after"
    using Cons_nth_drop_Suc[OF bound] cell by simp
  have high': "carry_out False (rev (9 # ?after)) = c"
    using high dropped by simp
  show ?thesis using q19_eq_first_physical_cell[OF valid' low' high'] split len by simp
qed

lemma q19_eq_wire:
  "carry_out c (replicate n 9) = c"
  by (induction n) (simp_all add: carry_out_def domain_def)

theorem q19_eq_block_source_cell:
  assumes valid: "valid_pair (prefix @ replicate n 9 @ suffix)"
    and inlets: "carry_out False prefix = c" "carry_out False (rev suffix) = c"
    and bounds: "0 < k" "Suc k < n"
  shows "step (prefix @ replicate n 9 @ suffix) ! (length prefix + k) =
    (if c then 0 else 18)"
proof -
  let ?source = "prefix @ replicate n 9 @ suffix"
  let ?i = "length prefix + k"
  have positive: "0 < ?i" using bounds by simp
  have bound: "Suc ?i < length ?source" using bounds by simp
  have prior_index: "?i - 1 = length prefix + (k - 1)" using bounds by arith
  have prior_inside: "k - 1 < n" using bounds by arith
  have previous: "?source ! (?i - 1) = 9"
    using prior_inside prior_index by (simp add: nth_append)
  have current: "?source ! ?i = 9" using bounds by (simp add: nth_append)
  have following: "?source ! Suc ?i = 9" using bounds by (simp add: nth_append)
  note cell = previous current following
  have low: "carry_out False (take ?i ?source) = c"
    using inlets bounds by (simp add: take_append carry_out_append q19_eq_wire)
  have high: "carry_out False (rev (drop (Suc ?i) ?source)) = c"
    using inlets bounds by (simp add: drop_append carry_out_append q19_eq_wire)
  show ?thesis by (rule q19_eq_first_physical_at[OF valid positive bound cell low high])
qed

theorem q19_fixed_reset_physical_cell:
  assumes valid: "valid_pair (before @ [s, s, s] @ after)"
    and symbol: "s = 0 \<or> s = 18"
  shows "step (before @ [s, s, s] @ after) ! (length before + 1) = s"
proof -
  let ?source = "before @ [s, s, s] @ after"
  let ?prefix = "before @ [s]"
  let ?suffix = "s # after"
  have bounded: "\<forall>x\<in>set ?source. x < 19"
  proof
    fix x assume "x \<in> set ?source"
    then have "x \<le> 18" using valid by (auto simp: valid_pair_def)
    then show "x < 19" by arith
  qed
  have prefix: "\<forall>x\<in>set ?prefix. x < 19" using bounded by auto
  have suffix: "\<forall>x\<in>set ?suffix. x < 19" using bounded by auto
  have cell: "s < 19" using symbol by auto
  have left: "carry_out False ?prefix = (10 \<le> s)"
    using symbol by (auto simp: carry_out_append carry_out_def domain_def)
  have right: "carry_out False (rev ?suffix) = (10 \<le> s)"
    using symbol by (auto simp: carry_out_append carry_out_def domain_def)
  have through: "carry_apply (domain s) (10 \<le> s) = (10 \<le> s)"
    using symbol by (auto simp: domain_def)
  have selected:
    "reverse_emit (reverse_left_fold ?prefix) s (reverse_right_fold ?suffix) = s"
  proof (cases "carry_out False ?source")
    case True
    have emitted: "reverse_emit (reverse_left_fold ?prefix) s (reverse_right_fold ?suffix) =
      growth_pair_step s (last ?prefix) (carry_bit (carry_out False ?prefix))
        (carry_bit (carry_apply (domain s) (carry_out False (rev ?suffix))))"
      by (rule reverse_emit_growth_interior[OF prefix suffix cell _])
        (use True in \<open>simp_all add: carry_out_append carry_out_def\<close>)
    show ?thesis using emitted left right through symbol
      by (auto simp: growth_pair_step_def carry_bit_def)
  next
    case False
    have emitted: "reverse_emit (reverse_left_fold ?prefix) s (reverse_right_fold ?suffix) =
      mirror_pair_step s (carry_bit (carry_out False ?prefix))
        (carry_bit (carry_out False (rev ?suffix)))"
      by (rule reverse_emit_no_growth_cell[OF prefix suffix cell])
        (use False in \<open>simp add: carry_out_append carry_out_def\<close>)
    show ?thesis using emitted left right symbol
      by (auto simp: mirror_pair_step_def carry_bit_def)
  qed
  show ?thesis using slab_core_physical_scan[OF valid, of "length before + 1"] selected
    by (simp add: nth_append take_append drop_append)
qed

theorem q19_fixed_reset_physical_at:
  assumes valid: "valid_pair source" and positive: "0 < i"
    and bound: "Suc i < length source"
    and cell: "source ! (i - 1) = s" "source ! i = s" "source ! Suc i = s"
    and symbol: "s = 0 \<or> s = 18"
  shows "step source ! i = s"
proof -
  let ?before = "take (i - 1) source"
  let ?after = "drop (Suc (Suc i)) source"
  have ibound: "i < length source" using bound by arith
  have prior: "i - 1 < length source" using positive ibound by arith
  have take1: "take i source = ?before @ [source ! (i - 1)]"
    using take_Suc_conv_app_nth[OF prior] positive by simp
  have take2: "take (Suc i) source = ?before @ [source ! (i - 1), source ! i]"
    using take_Suc_conv_app_nth[OF ibound] take1 by simp
  have split: "source = ?before @ [s, s, s] @ ?after"
    using id_take_nth_drop[OF bound] take2 cell by simp
  have len: "length ?before + 1 = i" using positive ibound by simp
  have valid': "valid_pair (?before @ [s, s, s] @ ?after)"
    using valid split by simp
  show ?thesis using q19_fixed_reset_physical_cell[OF valid' symbol] split len by simp
qed

theorem q19_fixed_reset_causal_return:
  assumes valid: "valid_pair source" and symbol: "s = 0 \<or> s = 18"
    and left: "ticks \<le> i" and right: "i + ticks < length source"
    and initial: "\<And>j. i - ticks \<le> j \<Longrightarrow> j \<le> i + ticks \<Longrightarrow> source ! j = s"
  shows "run step ticks source ! i = s"
  using left right initial
proof (induction ticks arbitrary: i)
  case 0
  then show ?case by simp
next
  case (Suc ticks)
  let ?current = "run step ticks source"
  have width: "length source \<le> length ?current"
    using reverse_add_run_width_bounds[of source ticks] by simp
  have valid_current: "valid_pair ?current" by (rule valid_pair_run[OF valid])
  have positive: "0 < i" using Suc.prems(1) by arith
  have bound: "Suc i < length ?current" using Suc.prems(2) width by arith
  have at: "?current ! j = s" if near: "i - 1 \<le> j" "j \<le> Suc i" for j
  proof -
    have lower: "ticks \<le> j" using Suc.prems(1) near by arith
    have upper: "j + ticks < length source" using Suc.prems(2) near by arith
    have initial': "source ! k = s"
      if "j - ticks \<le> k" "k \<le> j + ticks" for k
      using Suc.prems(3)[of k] Suc.prems(1) near that by simp
    show ?thesis by (rule Suc.IH[OF lower upper initial'])
  qed
  have local: "?current ! (i - 1) = s" "?current ! i = s" "?current ! Suc i = s"
    using at[of "i - 1"] at[of i] at[of "Suc i"] positive by auto
  have next_cell: "step ?current ! i = s"
    by (rule q19_fixed_reset_physical_at[OF valid_current positive bound local symbol])
  show ?case using next_cell by (simp add: run_commutes_with_step funpow_swap1)
qed

lemma q19_eq_source_selected_digit:
  assumes "i < length source" "source ! i = 9" "carry_out False (take i source) = c"
  shows "digits source ! i = (if c then 0 else 9)"
  using assms emit_nth_carry_prefix[of i source False]
  by (cases c; simp add: digits_def nth_append length_emit)

lemma q19_fixed_source_selected_digit:
  assumes "0 < i" "i < length source" "source ! (i - 1) = s"
    "source ! i = s" "s = 0 \<or> s = 18"
  shows "digits source ! i = (if s = 0 then 0 else 9)"
proof -
  have prior: "i - 1 < length source" using assms by arith
  have take_i: "take i source = take (i - 1) source @ [s]"
    using take_Suc_conv_app_nth[OF prior] assms by simp
  have inlet: "carry_out False (take i source) = (s = 18)"
    using assms take_i by (auto simp: carry_out_append carry_out_def domain_def)
  show ?thesis using emit_nth_carry_prefix[OF assms(2), of False] assms inlet
    by (auto simp: digits_def nth_append length_emit)
qed

theorem q19_first_row_to_selected_digit:
  assumes valid: "valid_pair source"
    and bounds: "Suc ticks < i" "i + Suc ticks < length source"
    and first: "\<And>j. i - Suc ticks \<le> j \<Longrightarrow> j \<le> i + ticks \<Longrightarrow>
      step source ! j = (if c then 0 else 18)"
  shows "digits (run step ticks (step source)) ! i = (if c then 0 else 9)"
proof -
  let ?s = "(if c then 0 else 18)::nat"
  let ?next = "step source"
  let ?last = "run step ticks ?next"
  have symbol: "?s = 0 \<or> ?s = 18" by simp
  have next_valid: "valid_pair ?next" using valid_pair_run[OF valid, of 1] by simp
  have next_width: "length source \<le> length ?next"
    using reverse_add_run_width_bounds[of source 1] by simp
  have last_width: "length ?next \<le> length ?last"
    using reverse_add_run_width_bounds[of ?next ticks] by simp
  have prev_init: "?next ! j = ?s" if "i - 1 - ticks \<le> j" "j \<le> i - 1 + ticks" for j
    using first[of j] bounds that by simp
  have here_init: "?next ! j = ?s" if "i - ticks \<le> j" "j \<le> i + ticks" for j
    using first[of j] bounds that by simp
  have prev: "?last ! (i - 1) = ?s"
    by (rule q19_fixed_reset_causal_return[OF next_valid symbol, of ticks "i - 1"])
      (use bounds next_width prev_init in auto)
  have here: "?last ! i = ?s"
    by (rule q19_fixed_reset_causal_return[OF next_valid symbol, of ticks i])
      (use bounds next_width here_init in auto)
  have selected: "digits ?last ! i = (if ?s = 0 then 0 else 9)"
    by (rule q19_fixed_source_selected_digit[where i=i and source="?last" and s="?s", OF _ _ prev here symbol])
      (use bounds next_width last_width in auto)
  show ?thesis using selected by (cases c; simp)
qed

theorem q19_eq_block_to_selected_digit:
  assumes valid: "valid_pair (prefix @ replicate n 9 @ suffix)"
    and inlets: "carry_out False prefix = c" "carry_out False (rev suffix) = c"
    and bounds: "Suc (Suc ticks) < k" "k + Suc (Suc ticks) < n"
  shows "digits (run step ticks (step (prefix @ replicate n 9 @ suffix))) !
      (length prefix + k) = (if c then 0 else 9)"
proof -
  let ?source = "prefix @ replicate n 9 @ suffix"
  let ?i = "length prefix + k"
  have left: "Suc ticks < ?i" using bounds by simp
  have right: "?i + Suc ticks < length ?source" using bounds by simp
  have first: "step ?source ! j = (if c then 0 else 18)"
    if range: "?i - Suc ticks \<le> j" "j \<le> ?i + ticks" for j
  proof -
    let ?offset = "j - length prefix"
    have eq: "j = length prefix + ?offset" using bounds range by arith
    have lower: "0 < ?offset" using bounds range by arith
    have upper: "Suc ?offset < n" using bounds range by arith
    show ?thesis using q19_eq_block_source_cell[OF valid inlets lower upper] eq by simp
  qed
  show ?thesis by (rule q19_first_row_to_selected_digit[OF valid left right first])
qed

corollary q19_eq_point_guard_selected_digit:
  assumes valid: "valid_pair (prefix @ replicate n 9 @ suffix)"
    and bounds: "Suc (Suc ticks) < k" "k + Suc (Suc ticks) < n"
    and low: "carry_out False (take (length prefix + k)
      (prefix @ replicate n 9 @ suffix)) = c"
    and high: "carry_out False (rev (drop (Suc (length prefix + k))
      (prefix @ replicate n 9 @ suffix))) = c"
  shows "digits (run step ticks (step (prefix @ replicate n 9 @ suffix))) !
      (length prefix + k) = (if c then 0 else 9)"
proof -
  have low': "carry_out False prefix = c"
    using low bounds by (simp add: take_append carry_out_append q19_eq_wire)
  have high': "carry_out False (rev suffix) = c"
    using high bounds by (simp add: drop_append carry_out_append q19_eq_wire)
  show ?thesis by (rule q19_eq_block_to_selected_digit[OF valid low' high' bounds])
qed

corollary q19_eq_issued_inlets_selected_digit:
  fixes prefix suffix :: "nat list" and n k ticks :: nat and c :: bool
  defines "source \<equiv> prefix @ replicate n 9 @ suffix"
    and "i \<equiv> length prefix + k"
  assumes valid: "valid_pair source"
    and bounds: "Suc (Suc ticks) < k" "k + Suc (Suc ticks) < n"
    and low: "carry_out False (take i source) = c"
    and high: "carry_out False (take (length source - Suc i) source) = c"
  shows "digits (run step ticks (step source)) ! i = (if c then 0 else 9)"
proof -
  have reflected: "rev source = source" using valid by (simp add: valid_pair_def)
  have high': "carry_out False (rev (drop (Suc i) source)) = c"
    using high reflected by (simp add: rev_drop)
  show ?thesis
    using q19_eq_point_guard_selected_digit[of prefix n suffix ticks k c]
      valid bounds low high' by (simp add: source_def i_def)
qed

ML \<open>
  val checked = @{thms q19_eq_issued_inlets_selected_digit};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Q19 selected digit depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
      error "Skipped Q19 selected digit proof" else ();
\<close>

end
