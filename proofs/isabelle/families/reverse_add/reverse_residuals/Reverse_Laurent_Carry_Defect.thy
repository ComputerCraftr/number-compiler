theory Reverse_Laurent_Carry_Defect
  imports Reverse_Laurent_Source_Refinement Reverse_Punctured_Run_Pairing
begin

text \<open>This bridge proves one source-bound pair-field tick by mirroring and
normalizing the half tape, pairing emitted digits, and decoding the next field.
It assumes no endpoint equality; different run partitions agree because
normalization and pairing depend only on the exact expanded word.\<close>

definition reverse_laurent_drop_last_run_symbol ::
    "punctured_runs \<Rightarrow> punctured_runs" where
  "reverse_laurent_drop_last_run_symbol runs =
    rev (punctured_run_advance 1 (rev runs))"

definition reverse_laurent_full_runs ::
    "punctured_runs \<Rightarrow> bool \<Rightarrow> punctured_runs" where
  "reverse_laurent_full_runs half is_odd =
    half @ rev (if is_odd then
      reverse_laurent_drop_last_run_symbol half else half)"

fun reverse_laurent_switches_from ::
    "nat \<Rightarrow> bool \<Rightarrow> punctured_runs \<Rightarrow> nat list" where
  "reverse_laurent_switches_from position incoming [] = []"
| "reverse_laurent_switches_from position incoming ((symbol,run_length)#runs) =
    (let following =
        (if run_length = 0 then incoming else punctured_run_exit symbol incoming)
     in (if following = incoming then [] else [Suc position]) @
       reverse_laurent_switches_from (position + run_length) following runs)"

definition reverse_laurent_switches :: "punctured_runs \<Rightarrow> nat list" where
  "reverse_laurent_switches runs =
    reverse_laurent_switches_from 0 False runs"

fun reverse_laurent_carry_trace :: "bool \<Rightarrow> punctured_runs \<Rightarrow> bool list" where
  "reverse_laurent_carry_trace incoming [] = []"
| "reverse_laurent_carry_trace incoming ((symbol,run_length)#runs) =
    (let following =
        (if run_length = 0 then incoming
         else punctured_run_exit symbol incoming)
     in replicate run_length following @
       reverse_laurent_carry_trace following runs)"

lemma reverse_laurent_radix19_carries_append:
  "radix19_carries (left @ right) incoming =
    radix19_carries left incoming @
      radix19_carries right (radix19_final_carry left incoming)"
  by (induction left arbitrary: incoming) simp_all

lemma reverse_laurent_radix19_carries_replicate:
  fixes count :: nat
  shows "radix19_carries (replicate count symbol) incoming =
    replicate count (punctured_run_exit symbol incoming)"
  by (induction count arbitrary: incoming)
    (simp_all add: punctured_run_exit_def carry_domain_idempotent)

lemma reverse_laurent_radix19_final_replicate:
  fixes count :: nat
  shows "radix19_final_carry (replicate count symbol) incoming =
    (if count = 0 then incoming else punctured_run_exit symbol incoming)"
  by (induction count arbitrary: incoming)
    (simp_all add: punctured_run_exit_def carry_domain_idempotent)

lemma reverse_laurent_carry_trace_refines_radix19:
  "reverse_laurent_carry_trace incoming runs =
    radix19_carries (punctured_expand_runs runs) incoming"
proof (induction runs arbitrary: incoming)
  case Nil
  then show ?case by simp
next
  case (Cons run runs)
  obtain symbol run_length where run: "run = (symbol,run_length)"
    by (cases run) auto
  let ?following =
    "(if run_length = 0 then incoming else
      punctured_run_exit symbol incoming)"
  have run_carries:
    "radix19_carries (replicate run_length symbol) incoming =
      replicate run_length ?following"
  proof -
    have exact_run:
      "radix19_carries (replicate run_length symbol) incoming =
        replicate run_length (punctured_run_exit symbol incoming)"
      by (rule reverse_laurent_radix19_carries_replicate)
    show ?thesis
    proof (cases run_length)
      case 0
      then show ?thesis using exact_run by simp
    next
      case (Suc count)
      have following:
        "?following = punctured_run_exit symbol incoming"
        using Suc by simp
      show ?thesis using exact_run following by simp
    qed
  qed
  have run_exit:
    "radix19_final_carry (replicate run_length symbol) incoming =
      ?following"
  proof -
    have exact_exit:
      "radix19_final_carry (replicate run_length symbol) incoming =
        (if run_length = 0 then incoming else punctured_run_exit symbol incoming)"
      by (rule reverse_laurent_radix19_final_replicate)
    show ?thesis using exact_exit by simp
  qed
  have tail:
    "reverse_laurent_carry_trace ?following runs =
      radix19_carries (punctured_expand_runs runs) ?following"
    by (rule Cons.IH)
  show ?case using run_carries run_exit tail
    by (simp add: run reverse_laurent_radix19_carries_append Let_def)
qed

lemma reverse_laurent_radix19_final_matches_carry_out:
  "radix19_final_carry symbols incoming = carry_out incoming symbols"
  by (induction symbols arbitrary: incoming)
     (simp_all add: carry_out_def)

lemma reverse_laurent_radix19_carries_last:
  assumes nonempty: "symbols \<noteq> []"
  shows "last (radix19_carries symbols incoming) =
    radix19_final_carry symbols incoming"
  using nonempty
proof (induction symbols arbitrary: incoming)
  case Nil
  then show ?case by simp
next
  case (Cons symbol symbols)
  let ?next = "carry_apply (domain symbol) incoming"
  show ?case using Cons.IH[of ?next]
    by (cases symbols) simp_all
qed

definition reverse_laurent_internal_carry_mask :: "nat list \<Rightarrow> nat" where
  "reverse_laurent_internal_carry_mask symbols =
    decimal_list_value (rev (map carry_bit
      (butlast (radix19_carries symbols False))))"

lemma reverse_laurent_internal_mask_snoc:
  "reverse_laurent_internal_carry_mask (symbols @ [symbol]) =
    carry_bit (carry_out False symbols) +
      10 * reverse_laurent_internal_carry_mask symbols"
proof (cases symbols)
  case Nil
  then show ?thesis
    by (simp add: reverse_laurent_internal_carry_mask_def
        reverse_laurent_radix19_final_matches_carry_out
        carry_out_def carry_bit_def)
next
  case (Cons first rest)
  have nonempty: "symbols \<noteq> []" using Cons by simp
  have last_carry:
    "last (radix19_carries symbols False) = carry_out False symbols"
    using reverse_laurent_radix19_carries_last[OF nonempty]
    by (simp add: reverse_laurent_radix19_final_matches_carry_out)
  have trace_nonempty: "radix19_carries symbols False \<noteq> []"
    using Cons by (cases symbols) simp_all
  have prefix_split:
    "radix19_carries symbols False =
      butlast (radix19_carries symbols False) @
        [carry_out False symbols]"
  proof -
    have split:
      "radix19_carries symbols False =
        butlast (radix19_carries symbols False) @
          [last (radix19_carries symbols False)]"
      by (rule sym, rule append_butlast_last_id[OF trace_nonempty])
    have terminal:
      "[last (radix19_carries symbols False)] =
        [carry_out False symbols]"
      using last_carry by simp
    show ?thesis using split terminal by simp
  qed
  have appended_trace:
    "radix19_carries (symbols @ [symbol]) False =
      radix19_carries symbols False @
        [carry_out False (symbols @ [symbol])]"
    by (simp add: reverse_laurent_radix19_carries_append
        reverse_laurent_radix19_final_matches_carry_out
        carry_out_append carry_out_def)
  have new_internal:
    "reverse_laurent_internal_carry_mask (symbols @ [symbol]) =
      decimal_list_value
        (rev (map carry_bit (radix19_carries symbols False)))"
    using appended_trace trace_nonempty
    by (simp add: reverse_laurent_internal_carry_mask_def)
  have old_split:
    "map carry_bit (radix19_carries symbols False) =
      map carry_bit (butlast (radix19_carries symbols False)) @
        [carry_bit (carry_out False symbols)]"
  proof -
    have mapped:
      "map carry_bit (radix19_carries symbols False) =
        map carry_bit
          (butlast (radix19_carries symbols False) @
            [carry_out False symbols])"
      by (rule arg_cong[OF prefix_split, where f="map carry_bit"])
    show ?thesis using mapped
      by (simp only: map_append list.map)
  qed
  have old_value:
    "decimal_list_value
        (rev (map carry_bit (radix19_carries symbols False))) =
      carry_bit (carry_out False symbols) +
        10 * reverse_laurent_internal_carry_mask symbols"
    using old_split
    by (simp add: reverse_laurent_internal_carry_mask_def
        decimal_list_value.simps)
  show ?thesis
    using new_internal old_value by simp
qed

lemma reverse_laurent_emitted_reverse_value_snoc:
  "decimal_list_value (rev (emit False (symbols @ [symbol]))) =
    (symbol + carry_bit (carry_out False symbols)) mod 10 +
      10 * decimal_list_value (rev (emit False symbols))"
  by (simp add: emit_append carry_out_def carry_bit_def)

lemma reverse_laurent_raw_reverse_value_snoc:
  "decimal_list_value (rev (symbols @ [symbol])) =
    symbol + 10 * decimal_list_value (rev symbols)"
  by simp

theorem reverse_laurent_reflected_carry_defect:
  assumes bounded: "\<forall>symbol\<in>set symbols. symbol \<le> 18"
  shows "int (decimal_list_value (rev symbols)) -
      int (decimal_list_value (rev (emit False symbols))) =
    99 * int (reverse_laurent_internal_carry_mask symbols) +
      10 * int (carry_bit (carry_out False symbols))"
proof -
  have recurrence:
    "(\<forall>item\<in>set symbols. item \<le> 18) \<longrightarrow>
      int (decimal_list_value (rev symbols)) -
        int (decimal_list_value (rev (emit False symbols))) =
      99 * int (reverse_laurent_internal_carry_mask symbols) +
        10 * int (carry_bit (carry_out False symbols))"
  proof (induction symbols rule: rev_induct)
    case Nil
    then show ?case
      by (simp add: reverse_laurent_internal_carry_mask_def
          carry_bit_def carry_out_def)
  next
    case (snoc symbol symbols)
    show ?case
    proof
      assume all_bounded: "\<forall>item\<in>set (symbols @ [symbol]). item \<le> 18"
      have symbol_bound: "symbol \<le> 18"
        using all_bounded by auto
      have prefix_bound: "\<forall>item\<in>set symbols. item \<le> 18"
        using all_bounded by auto
      have prefix:
        "int (decimal_list_value (rev symbols)) -
            int (decimal_list_value (rev (emit False symbols))) =
          99 * int (reverse_laurent_internal_carry_mask symbols) +
            10 * int (carry_bit (carry_out False symbols))"
        by (rule mp[OF snoc.IH prefix_bound])
      let ?incoming = "carry_out False symbols"
      let ?following = "carry_apply (domain symbol) ?incoming"
      have digit_balance:
        "int symbol + int (carry_bit ?incoming) =
          int ((symbol + carry_bit ?incoming) mod 10) +
            10 * int (carry_bit ?following)"
      proof -
        have balance:
          "(symbol + carry_bit ?incoming) mod 10 +
            10 * carry_bit ?following =
          symbol + carry_bit ?incoming"
          using carry_digit_balance[OF symbol_bound, of ?incoming]
          by (simp add: carry_bit_def)
        show ?thesis using balance by simp
      qed
      have carry_step:
        "carry_out False (symbols @ [symbol]) = ?following"
        by (simp add: carry_out_append carry_out_def)
      have mask_step:
        "reverse_laurent_internal_carry_mask (symbols @ [symbol]) =
          carry_bit ?incoming +
            10 * reverse_laurent_internal_carry_mask symbols"
        by (simp add: reverse_laurent_internal_mask_snoc)
      have raw_step:
        "decimal_list_value (rev (symbols @ [symbol])) =
          symbol + 10 * decimal_list_value (rev symbols)"
        by (rule reverse_laurent_raw_reverse_value_snoc)
      have emitted_step:
        "decimal_list_value (rev (emit False (symbols @ [symbol]))) =
          (symbol + carry_bit ?incoming) mod 10 +
            10 * decimal_list_value (rev (emit False symbols))"
        by (rule reverse_laurent_emitted_reverse_value_snoc)
      show "int (decimal_list_value (rev (symbols @ [symbol]))) -
          int (decimal_list_value (rev (emit False (symbols @ [symbol])))) =
        99 * int (reverse_laurent_internal_carry_mask (symbols @ [symbol])) +
          10 * int (carry_bit (carry_out False (symbols @ [symbol])))"
        using prefix digit_balance carry_step mask_step raw_step emitted_step
        by (simp add: algebra_simps)
    qed
  qed
  show ?thesis by (rule mp[OF recurrence bounded])
qed

theorem reverse_laurent_aligned_carry_defect:
  assumes valid: "valid_pair symbols"
  shows "int (reverse_add_pair_term symbols) -
      int (reverse_add_pair_reverse symbols div
        10^(carry_bit (carry_out False symbols))) =
    99 * int (reverse_laurent_internal_carry_mask symbols) +
      10 * int (carry_bit (carry_out False symbols))"
proof -
  have bounded: "\<forall>symbol\<in>set symbols. symbol \<le> 18"
    using valid by (auto simp: valid_pair_def)
  have symmetric: "rev symbols = symbols"
    using valid by (simp add: valid_pair_def)
  have term_value:
    "reverse_add_pair_term symbols =
      decimal_list_value (rev symbols)"
  proof -
    have preserved:
      "decimal_list_value (digits symbols) =
        decimal_list_value symbols"
      by (rule digits_preserve_decimal_value[OF bounded])
    show ?thesis using preserved symmetric
      by (simp add: reverse_add_pair_term_def)
  qed
  have reverse_cut:
    "reverse_add_pair_reverse symbols div
        10^(carry_bit (carry_out False symbols)) =
      decimal_list_value (rev (emit False symbols))"
  proof (cases "carry_out False symbols")
    case False
    then show ?thesis
      by (simp add: reverse_add_pair_reverse_def digits_def
          carry_bit_def carry_out_def)
  next
    case True
    have reverse_value:
      "reverse_add_pair_reverse symbols =
        1 + 10 * decimal_list_value (rev (emit False symbols))"
      using True
      by (simp add: reverse_add_pair_reverse_def digits_def
          carry_bit_def carry_out_def)
    show ?thesis
      using reverse_value True
      by (simp add: div_add1_eq mult.commute carry_bit_def carry_out_def)
  qed
  have defect:
    "int (decimal_list_value (rev symbols)) -
      int (decimal_list_value (rev (emit False symbols))) =
      99 * int (reverse_laurent_internal_carry_mask symbols) +
        10 * int (carry_bit (carry_out False symbols))"
    by (rule reverse_laurent_reflected_carry_defect[OF bounded])
  show ?thesis using term_value reverse_cut defect by simp
qed

theorem reverse_q19_dyadic_affine:
  assumes valid: "valid_pair symbols"
  defines "b \<equiv> carry_bit (carry_out False symbols)"
    and "c \<equiv> reverse_laurent_internal_carry_mask symbols"
  shows "int (reverse_add_pair_term (step symbols)) =
    (1 + 10^b) * int (reverse_add_pair_term symbols) -
      99 * int (if b = 0 then c else 10*c+1)"
proof -
  have successor: "reverse_add_pair_term (step symbols) =
      reverse_add_pair_term symbols + reverse_add_pair_reverse symbols"
    by (rule reverse_add_completed_pair_successor[OF valid])
  have aligned: "int (reverse_add_pair_term symbols) -
      int (reverse_add_pair_reverse symbols div 10^b) =
      99 * int c + 10 * int b"
    unfolding b_def c_def by (rule reverse_laurent_aligned_carry_defect[OF valid])
  show ?thesis
  proof (cases "carry_out False symbols")
    case False
    then have "b = 0" unfolding b_def by (simp add: carry_bit_def)
    then show ?thesis using aligned successor by (simp; linarith)
  next
    case True
    then have birth: "b = 1" unfolding b_def by (simp add: carry_bit_def)
    have reverse_eq: "reverse_add_pair_reverse symbols =
      1 + 10 * decimal_list_value (rev (emit False symbols))"
      using True by (simp add: reverse_add_pair_reverse_def digits_def
        carry_bit_def carry_out_def)
    have reverse_split: "int (reverse_add_pair_reverse symbols) =
      1 + 10 * int (reverse_add_pair_reverse symbols div 10)"
      using reverse_eq by (simp add: div_add1_eq mult.commute)
    show ?thesis using aligned successor reverse_split birth
      by (simp; linarith)
  qed
qed

corollary reverse_laurent_aligned_carry_defect_mod:
  assumes valid: "valid_pair symbols"
  shows "(int (reverse_add_pair_term symbols) -
      int (reverse_add_pair_reverse symbols div
        10^(carry_bit (carry_out False symbols)))) mod
      (99::int) =
    (10 * int (carry_bit (carry_out False symbols))) mod 99"
proof -
  have exact_defect: "int (reverse_add_pair_term symbols) -
      int (reverse_add_pair_reverse symbols div
        10^(carry_bit (carry_out False symbols))) =
      99 * int (reverse_laurent_internal_carry_mask symbols) +
        10 * int (carry_bit (carry_out False symbols))"
    by (rule reverse_laurent_aligned_carry_defect[OF valid])
  show ?thesis using exact_defect by simp
qed

fun reverse_laurent_switch_trace :: "nat \<Rightarrow> bool \<Rightarrow> bool list \<Rightarrow> nat list" where
  "reverse_laurent_switch_trace position incoming [] = []"
| "reverse_laurent_switch_trace position incoming (following#trace) =
    (if following = incoming then [] else [Suc position]) @
      reverse_laurent_switch_trace (Suc position) following trace"

ML \<open>
  val checked = @{thms reverse_laurent_reflected_carry_defect reverse_laurent_aligned_carry_defect
    reverse_q19_dyadic_affine};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Reverse Laurent carry defect depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Reverse Laurent carry defect proof" else ();
\<close>

end
