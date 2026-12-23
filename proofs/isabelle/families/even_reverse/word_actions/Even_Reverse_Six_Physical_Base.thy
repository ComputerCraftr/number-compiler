theory Even_Reverse_Six_Physical_Base
  imports Even_Reverse_Six_Seams
begin

text \<open>The word is most-significant digit first. Reversal makes its input
order the least-significant order of the multiplication. The carry and
emitted digit are exactly the quotient and remainder of 3*d+c by 6.\<close>

definition six_digit :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "six_digit carry digit = ((3 * digit + carry) div 6, (3 * digit + carry) mod 6)"

lemma six_digit_0_0: "six_digit 0 0 = (0, 0)"
  by (simp add: six_digit_def)

lemma six_digit_0_1: "six_digit 0 1 = (0, 3)"
  by (simp add: six_digit_def)

lemma six_digit_0_2: "six_digit 0 2 = (1, 0)"
  by (simp add: six_digit_def)

lemma six_digit_0_3: "six_digit 0 3 = (1, 3)"
  by (simp add: six_digit_def)

lemma six_digit_0_4: "six_digit 0 4 = (2, 0)"
  by (simp add: six_digit_def)

lemma six_digit_0_5: "six_digit 0 5 = (2, 3)"
  by (simp add: six_digit_def)

lemma six_digit_1_0: "six_digit 1 0 = (0, 1)"
  by (simp add: six_digit_def)

lemma six_digit_1_1: "six_digit 1 1 = (0, 4)"
  by (simp add: six_digit_def)

lemma six_digit_1_2: "six_digit 1 2 = (1, 1)"
  by (simp add: six_digit_def)

lemma six_digit_1_3: "six_digit 1 3 = (1, 4)"
  by (simp add: six_digit_def)

lemma six_digit_1_4: "six_digit 1 4 = (2, 1)"
  by (simp add: six_digit_def)

lemma six_digit_1_5: "six_digit 1 5 = (2, 4)"
  by (simp add: six_digit_def)

lemma six_digit_2_0: "six_digit 2 0 = (0, 2)"
  by (simp add: six_digit_def)

lemma six_digit_2_1: "six_digit 2 1 = (0, 5)"
  by (simp add: six_digit_def)

lemma six_digit_2_2: "six_digit 2 2 = (1, 2)"
  by (simp add: six_digit_def)

lemma six_digit_2_3: "six_digit 2 3 = (1, 5)"
  by (simp add: six_digit_def)

lemma six_digit_2_4: "six_digit 2 4 = (2, 2)"
  by (simp add: six_digit_def)

lemma six_digit_2_5: "six_digit 2 5 = (2, 5)"
  by (simp add: six_digit_def)

lemmas six_digit_table = six_digit_0_0 six_digit_0_1 six_digit_0_2 six_digit_0_3 six_digit_0_4 six_digit_0_5 six_digit_1_0 six_digit_1_1 six_digit_1_2 six_digit_1_3 six_digit_1_4 six_digit_1_5 six_digit_2_0 six_digit_2_1 six_digit_2_2 six_digit_2_3 six_digit_2_4 six_digit_2_5

definition six_physical :: "nat list \<Rightarrow> nat list" where
  "six_physical xs = (let (carry, out) = emit_step six_digit 0 xs;
      raw = (if carry = 0 then [] else [carry]) @ rev out;
      normalized = dropWhile ((=) 0) raw
    in if normalized = [] then [0] else normalized)"

fun six_lsd_value :: "nat list \<Rightarrow> nat" where
  "six_lsd_value [] = 0"
| "six_lsd_value (d # ds) = d + 6 * six_lsd_value ds"

definition six_msd_value :: "nat list \<Rightarrow> nat" where
  "six_msd_value xs = six_lsd_value (rev xs)"

lemma six_lsd_value_append:
  "six_lsd_value (xs @ ys) = six_lsd_value xs + 6 ^ length xs * six_lsd_value ys"
  by (induction xs) (simp_all add: algebra_simps)

lemma emit_step_length:
  "length (snd (emit_step f c xs)) = length xs"
proof (induction xs arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  obtain next_carry digit where one: "f c d = (next_carry, digit)"
    by (cases "f c d") auto
  obtain final_state emitted_digits where rest: "emit_step f next_carry ds = (final_state, emitted_digits)"
    by (cases "emit_step f next_carry ds") auto
  have length_output: "length emitted_digits = length ds"
    using Cons.IH[of next_carry] rest by simp
  show ?case using length_output
    by (simp only: emit_step.simps one rest Let_def case_prod_conv snd_conv length_Cons)
qed

lemma six_emit_arithmetic:
  "six_lsd_value (snd (emit_step six_digit c xs)) +
   6 ^ length xs * fst (emit_step six_digit c xs) = 3 * six_lsd_value xs + c"
proof (induction xs arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  obtain carry out where result:
    "emit_step six_digit ((3*d+c) div 6) ds = (carry, out)"
    by (cases "emit_step six_digit ((3*d+c) div 6) ds") auto
  have ih: "six_lsd_value out + 6 ^ length ds * carry =
    3 * six_lsd_value ds + (3*d+c) div 6"
    using Cons.IH[of "(3*d+c) div 6"] result by simp
  have euclid: "(3*d+c) mod 6 + 6 * ((3*d+c) div 6) = 3*d+c"
    using div_mult_mod_eq[of "3*d+c" "6::nat"] by simp
  have emitted: "emit_step six_digit c (d # ds) =
    (carry, ((3*d+c) mod 6) # out)"
    by (simp only: emit_step.simps six_digit_def Let_def case_prod_conv result)
  have "six_lsd_value (snd (emit_step six_digit c (d # ds))) +
      6 ^ length (d # ds) * fst (emit_step six_digit c (d # ds)) =
      (3*d+c) mod 6 + 6 * (six_lsd_value out + 6 ^ length ds * carry)"
    unfolding emitted by (simp add: algebra_simps)
  also have "... = (3*d+c) mod 6 + 6 * (3 * six_lsd_value ds + (3*d+c) div 6)"
    by (simp only: ih)
  also have "... = ((3*d+c) mod 6 + 6 * ((3*d+c) div 6)) +
      3 * (6 * six_lsd_value ds)"
    by (simp add: algebra_simps)
  also have "... = 3 * six_lsd_value (d # ds) + c"
    by (simp only: euclid six_lsd_value.simps; simp add: algebra_simps)
  finally show ?case .
qed

lemma six_drop_leading_zero_value:
  "six_msd_value (dropWhile ((=) 0) xs) = six_msd_value xs"
  by (induction xs) (auto simp: six_msd_value_def six_lsd_value_append)


lemma six_physical_known:
  assumes "emit_step six_digit 0 xs = (carry, out)"
  shows "six_physical xs = (let raw = (if carry = 0 then [] else [carry]) @ rev out;
      normalized = dropWhile ((=) 0) raw
    in if normalized = [] then [0] else normalized)"
  unfolding six_physical_def by (subst assms) (simp only: Let_def case_prod_conv)

lemma six_physical_emitted_one:
  assumes "emit_step six_digit 0 xs = (1, out)"
  shows "six_physical xs = 1 # rev out"
  using six_physical_known[OF assms] by (simp only: Let_def; simp)

lemma emit_step_join:
  assumes "emit_step f s xs = (t, a)" "emit_step f t ys = (u, b)"
  shows "emit_step f s (xs @ ys) = (u, a @ b)"
  using assms by (simp only: emit_step_append Let_def case_prod_conv)

lemma six_physical_numeric:
  "six_msd_value (six_physical xs) = 3 * six_msd_value (rev xs)"
proof -
  obtain carry out where emitted: "emit_step six_digit 0 xs = (carry, out)"
    by (cases "emit_step six_digit 0 xs") auto
  let ?raw = "(if carry = 0 then [] else [carry]) @ rev out"
  have length_out: "length out = length xs"
    using emit_step_length[of six_digit 0 xs] emitted by simp
  have arithmetic: "six_lsd_value out + 6 ^ length xs * carry = 3 * six_lsd_value xs"
    using six_emit_arithmetic[of 0 xs] emitted by simp
  have normalized: "six_msd_value (dropWhile ((=) 0) ?raw) = six_msd_value ?raw"
    by (rule six_drop_leading_zero_value)
  have physical_word: "six_physical xs =
    (if dropWhile ((=) 0) ?raw = [] then [0] else dropWhile ((=) 0) ?raw)"
    using six_physical_known[OF emitted] by (simp only: Let_def)
  have physical: "six_msd_value (six_physical xs) = six_msd_value ?raw"
  proof (cases "dropWhile ((=) 0) ?raw = []")
    case True
    have normalized_zero: "six_msd_value (dropWhile ((=) 0) ?raw) = 0"
      by (subst True) (simp only: six_msd_value_def rev.simps six_lsd_value.simps)
    have raw_zero: "six_msd_value ?raw = 0"
      by (rule trans[OF normalized[symmetric] normalized_zero])
    have physical_zero: "six_physical xs = [0]"
      by (rule trans[OF physical_word]) (rule if_P[OF True])
    have zero_value: "six_msd_value [0] = 0"
      by (simp only: six_msd_value_def rev.simps append_Nil six_lsd_value.simps)
    have physical_value_zero: "six_msd_value (six_physical xs) = 0"
    proof -
      have "six_msd_value (six_physical xs) = six_msd_value [0]"
        by (rule arg_cong[OF physical_zero])
      then show ?thesis by (rule trans[OF _ zero_value])
    qed
    show ?thesis by (rule trans[OF physical_value_zero raw_zero[symmetric]])
  next
    case False
    have physical_normalized: "six_physical xs = dropWhile ((=) 0) ?raw"
      by (rule trans[OF physical_word]) (rule if_not_P[OF False])
    have physical_value: "six_msd_value (six_physical xs) =
      six_msd_value (dropWhile ((=) 0) ?raw)"
      by (rule arg_cong[OF physical_normalized])
    show ?thesis by (rule trans[OF physical_value normalized])
  qed

  have raw_value: "six_msd_value ?raw = six_lsd_value out + 6 ^ length xs * carry"
    using length_out
    by (cases "carry = 0") (simp_all add: six_msd_value_def six_lsd_value_append)
  show ?thesis using physical raw_value arithmetic
    by (simp only: six_msd_value_def rev_rev_ident)
qed

fun six_iter :: "nat \<Rightarrow> nat list" where
  "six_iter 0 = [1]"
| "six_iter (Suc n) = six_physical (six_iter n)"

lemma repeat_word_snoc:
  "repeat_word xs n @ xs = xs @ repeat_word xs n"
  by (induction n) (simp_all add: append_assoc)

lemma repeat_word_snoc_tail:
  "repeat_word xs n @ (xs @ tail) = xs @ (repeat_word xs n @ tail)"
proof -
  have "(repeat_word xs n @ xs) @ tail = (xs @ repeat_word xs n) @ tail"
    by (rule arg_cong[OF repeat_word_snoc, where f="\<lambda>ys. ys @ tail"])
  then show ?thesis by (simp only: append_assoc)
qed

lemma rev_repeat_word:
  "rev (repeat_word xs n) = repeat_word (rev xs) n"
  by (induction n) (simp_all add: rev_append repeat_word_snoc)

lemma six_iter_numeral:
  "six_iter (numeral n) = six_physical (six_iter (pred_numeral n))"
  by (subst numeral_eq_Suc) (rule six_iter.simps)

lemma six_seed_step_0:
  "six_physical ([1]::nat list) = ([3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1]::nat list) = (0, ([3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_1:
  "six_physical ([3]::nat list) = ([1, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([3]::nat list) = (1, ([3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_2:
  "six_physical ([1, 3]::nat list) = ([1, 3, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3]::nat list) = (1, ([3, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_3:
  "six_physical ([1, 3, 3]::nat list) = ([1, 4, 3, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 3]::nat list) = (1, ([3, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_4:
  "six_physical ([1, 4, 3, 3]::nat list) = ([1, 4, 5, 0, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 3]::nat list) = (1, ([3, 0, 5, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_5:
  "six_physical ([1, 4, 5, 0, 3]::nat list) = ([1, 3, 2, 5, 0, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 5, 0, 3]::nat list) = (1, ([3, 0, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_6:
  "six_physical ([1, 3, 2, 5, 0, 3]::nat list) = ([1, 3, 2, 4, 1, 3, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 0, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_7:
  "six_physical ([1, 3, 2, 4, 1, 3, 3]::nat list) = ([1, 4, 3, 5, 1, 1, 3, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 3, 1, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_8:
  "six_physical ([1, 4, 3, 5, 1, 1, 3, 3]::nat list) = ([1, 4, 3, 3, 5, 4, 5, 0, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 1, 3, 3]::nat list) = (1, ([3, 0, 5, 4, 5, 3, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_9:
  "six_physical ([1, 4, 3, 3, 5, 4, 5, 0, 3]::nat list) = ([1, 3, 2, 5, 2, 4, 4, 5, 0, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 3, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 0, 5, 4, 4, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_10:
  "six_physical ([1, 3, 2, 5, 2, 4, 4, 5, 0, 3]::nat list) = ([1, 3, 2, 5, 2, 1, 2, 4, 1, 3, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 4, 4, 5, 0, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 1, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_step_11:
  "six_physical ([1, 3, 2, 5, 2, 1, 2, 4, 1, 3, 3]::nat list) = ([1, 4, 3, 5, 1, 0, 4, 2, 4, 1, 3, 3]::nat list)"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 1, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 4, 0, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted] by (simp add: Let_def)
qed

lemma six_seed_entry_12:
  "six_iter 12 = ([1, 4, 3, 5, 1, 0, 4, 2, 4, 1, 3, 3]::nat list)"
proof -
  have tick_1: "six_iter 1 = six_physical (six_iter 0)"
  proof -
    have index: "(1::nat) = Suc 0" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_2: "six_iter 2 = six_physical (six_iter 1)"
  proof -
    have index: "(2::nat) = Suc 1" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_3: "six_iter 3 = six_physical (six_iter 2)"
  proof -
    have index: "(3::nat) = Suc 2" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_4: "six_iter 4 = six_physical (six_iter 3)"
  proof -
    have index: "(4::nat) = Suc 3" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_5: "six_iter 5 = six_physical (six_iter 4)"
  proof -
    have index: "(5::nat) = Suc 4" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_6: "six_iter 6 = six_physical (six_iter 5)"
  proof -
    have index: "(6::nat) = Suc 5" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_7: "six_iter 7 = six_physical (six_iter 6)"
  proof -
    have index: "(7::nat) = Suc 6" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_8: "six_iter 8 = six_physical (six_iter 7)"
  proof -
    have index: "(8::nat) = Suc 7" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_9: "six_iter 9 = six_physical (six_iter 8)"
  proof -
    have index: "(9::nat) = Suc 8" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_10: "six_iter 10 = six_physical (six_iter 9)"
  proof -
    have index: "(10::nat) = Suc 9" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_11: "six_iter 11 = six_physical (six_iter 10)"
  proof -
    have index: "(11::nat) = Suc 10" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  have tick_12: "six_iter 12 = six_physical (six_iter 11)"
  proof -
    have index: "(12::nat) = Suc 11" by simp
    show ?thesis by (subst (1) index) (rule six_iter.simps(2))
  qed
  show ?thesis by (simp only: tick_12 tick_11 tick_10 tick_9 tick_8 tick_7 tick_6 tick_5 tick_4 tick_3 tick_2 tick_1 six_iter.simps(1) six_seed_step_0 six_seed_step_1 six_seed_step_2 six_seed_step_3 six_seed_step_4 six_seed_step_5 six_seed_step_6 six_seed_step_7 six_seed_step_8 six_seed_step_9 six_seed_step_10 six_seed_step_11)
qed

lemma six_left_carry_0:
  "emit_step six_digit 0 (repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_0:
  "emit_step six_digit 0 (repeat_word ([4, 2, 4, 1, 3, 1]::nat list) n) = (0, repeat_word ([0, 2, 1, 5, 3, 4]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_0_positive:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) (Suc n) @ ([4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) (Suc n) @ ([0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0]::nat list) = (0, ([3, 0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, (([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_0])
  have part2: "emit_step six_digit 0 ([4, 3, 5, 1, 0]::nat list) = (0, ([0, 5, 4, 5, 0]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 0]::nat list)) = (0, ((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 0 ([4, 2, 4, 1, 3, 1]::nat list) = (0, ([0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 0]::nat list)) @ ([4, 2, 4, 1, 3, 1]::nat list)) = (0, (((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0]::nat list)) @ ([0, 2, 1, 5, 3, 4]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 0]::nat list)) @ ([4, 2, 4, 1, 3, 1]::nat list)) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) n) = (0, ((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0]::nat list)) @ ([0, 2, 1, 5, 3, 4]::nat list)) @ repeat_word ([0, 2, 1, 5, 3, 4]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_0])
  have part5: "emit_step six_digit 0 ([4, 2, 4, 1, 3, 3]::nat list) = (1, ([0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 0]::nat list)) @ ([4, 2, 4, 1, 3, 1]::nat list)) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) n) @ ([4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0]::nat list)) @ ([0, 2, 1, 5, 3, 4]::nat list)) @ repeat_word ([0, 2, 1, 5, 3, 4]::nat list) n) @ ([0, 2, 1, 5, 3, 4]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 0]::nat list) @
       repeat_word ([4, 2, 4, 1, 3, 1]::nat list) (Suc n) @ ([4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0]::nat list)) @ ([0, 2, 1, 5, 3, 4]::nat list)) @ repeat_word ([0, 2, 1, 5, 3, 4]::nat list) n) @ ([0, 2, 1, 5, 3, 4]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n @ (0 # 5 # 4 # 5 # 0 # 1 # tail) =
      (0 # 5 # 4 # 5 # 0 # 1 # (repeat_word [0, 5, 4, 5, 0, 1] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n @ (0 # 5 # 4 # 5 # 0 # 1 # tail) =
      (0 # 5 # 4 # 5 # 0 # 1 # (repeat_word [0, 5, 4, 5, 0, 1] n @ tail))"
      using repeat_word_snoc_tail[of "([0, 5, 4, 5, 0, 1]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0]::nat list)) @ ([0, 2, 1, 5, 3, 4]::nat list)) @ repeat_word ([0, 2, 1, 5, 3, 4]::nat list) n) @ ([0, 2, 1, 5, 3, 4]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) (Suc n) @ ([0, 5, 4, 5, 0, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) (Suc n) @ ([4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_0 target_word[symmetric]]])
qed

lemma six_phase_0_zero:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) 0 @ ([4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) 0 @ ([0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 0, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 0, 5, 4, 5, 0, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_1:
  "emit_step six_digit 0 (repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_1:
  "emit_step six_digit 0 (repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) = (0, repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_1_positive:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) (Suc n) @ ([0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) (Suc n) @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0]::nat list) = (0, ([3, 0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, (([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_1])
  have part2: "emit_step six_digit 0 ([4, 3, 5, 1, 2, 0]::nat list) = (0, ([0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) = (0, ((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 0 ([0, 5, 4, 5, 0, 1]::nat list) = (0, ([0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) @ ([0, 5, 4, 5, 0, 1]::nat list)) = (0, (((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 3, 2, 5, 2, 3]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) = (0, ((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 3, 2, 5, 2, 3]::nat list)) @ repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_1])
  have part5: "emit_step six_digit 0 ([0, 5, 4, 5, 0, 3]::nat list) = (1, ([0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 3, 2, 5, 2, 3]::nat list)) @ repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n) @ ([0, 3, 2, 5, 2, 3]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @
       repeat_word ([0, 5, 4, 5, 0, 1]::nat list) (Suc n) @ ([0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 3, 2, 5, 2, 3]::nat list)) @ repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n) @ ([0, 3, 2, 5, 2, 3]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([0, 1, 0, 5, 4, 5]::nat list) n @ (0 # 1 # 0 # 5 # 4 # 5 # tail) =
      (0 # 1 # 0 # 5 # 4 # 5 # (repeat_word [0, 1, 0, 5, 4, 5] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([0, 1, 0, 5, 4, 5]::nat list) n @ (0 # 1 # 0 # 5 # 4 # 5 # tail) =
      (0 # 1 # 0 # 5 # 4 # 5 # (repeat_word [0, 1, 0, 5, 4, 5] n @ tail))"
      using repeat_word_snoc_tail[of "([0, 1, 0, 5, 4, 5]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 3, 2, 5, 2, 3]::nat list)) @ repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n) @ ([0, 3, 2, 5, 2, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) (Suc n) @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) n @ ([0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) (Suc n) @ ([0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_1 target_word[symmetric]]])
qed

lemma six_phase_1_zero:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) 0 @ ([0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) 0 @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 0, 5, 4, 5, 0, 1, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_2:
  "emit_step six_digit 0 (repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_2:
  "emit_step six_digit 2 (repeat_word ([0, 1, 0, 5, 4, 5]::nat list) n) = (2, repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_2_positive:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) (Suc n) @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0]::nat list) = (0, ([3, 3, 1, 4, 2, 4, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, (([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_2])
  have part2: "emit_step six_digit 0 ([3, 2, 5, 2, 3]::nat list) = (1, ([3, 1, 4, 2, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3]::nat list)) = (1, ((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 1 ([0, 1, 0, 5, 4, 5]::nat list) = (2, ([1, 3, 0, 3, 2, 5]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3]::nat list)) @ ([0, 1, 0, 5, 4, 5]::nat list)) = (2, (((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4]::nat list)) @ ([1, 3, 0, 3, 2, 5]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3]::nat list)) @ ([0, 1, 0, 5, 4, 5]::nat list)) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) n) = (2, ((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4]::nat list)) @ ([1, 3, 0, 3, 2, 5]::nat list)) @ repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_2])
  have part5: "emit_step six_digit 2 ([0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3]::nat list)) @ ([0, 1, 0, 5, 4, 5]::nat list)) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) n) @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4]::nat list)) @ ([1, 3, 0, 3, 2, 5]::nat list)) @ repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n) @ ([2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3]::nat list) @
       repeat_word ([0, 1, 0, 5, 4, 5]::nat list) (Suc n) @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4]::nat list)) @ ([1, 3, 0, 3, 2, 5]::nat list)) @ repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n) @ ([2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ (3 # 1 # 4 # 2 # 4 # 1 # tail) =
      (3 # 1 # 4 # 2 # 4 # 1 # (repeat_word [3, 1, 4, 2, 4, 1] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ (3 # 1 # 4 # 2 # 4 # 1 # tail) =
      (3 # 1 # 4 # 2 # 4 # 1 # (repeat_word [3, 1, 4, 2, 4, 1] n @ tail))"
      using repeat_word_snoc_tail[of "([3, 1, 4, 2, 4, 1]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4]::nat list)) @ ([1, 3, 0, 3, 2, 5]::nat list)) @ repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n) @ ([2, 3, 0, 3, 2, 5, 2, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n @ ([5, 2, 3, 0, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) (Suc n) @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n @ ([5, 2, 3, 0, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_2 target_word[symmetric]]])
qed

lemma six_phase_2_zero:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) 0 @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) 0 @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 4, 1, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_3:
  "emit_step six_digit 0 (repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_3:
  "emit_step six_digit 0 (repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) = (0, repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_3_positive:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0]::nat list) = (0, ([3, 3, 1, 4, 2, 4, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, (([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_3])
  have part2: "emit_step six_digit 0 ([3, 2, 5, 2, 3, 0]::nat list) = (0, ([3, 1, 4, 2, 4, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0]::nat list)) = (0, ((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 0 ([3, 1, 4, 2, 4, 1]::nat list) = (0, ([3, 4, 0, 2, 1, 5]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0]::nat list)) @ ([3, 1, 4, 2, 4, 1]::nat list)) = (0, (((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ ([3, 4, 0, 2, 1, 5]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0]::nat list)) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) = (0, ((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ ([3, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_3])
  have part5: "emit_step six_digit 0 ([3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0]::nat list)) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ ([3, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n) @ ([3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0]::nat list) @
       repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ ([3, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n) @ ([3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ (3 # 1 # 4 # 2 # 4 # 1 # tail) =
      (3 # 1 # 4 # 2 # 4 # 1 # (repeat_word [3, 1, 4, 2, 4, 1] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ (3 # 1 # 4 # 2 # 4 # 1 # tail) =
      (3 # 1 # 4 # 2 # 4 # 1 # (repeat_word [3, 1, 4, 2, 4, 1] n @ tail))"
      using repeat_word_snoc_tail[of "([3, 1, 4, 2, 4, 1]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ ([3, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n) @ ([3, 4, 0, 2, 1, 5, 3, 4]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3]::nat list) @ repeat_word ([5, 1, 2, 0, 4, 3]::nat list) n @ ([5, 1, 2, 0, 4, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3]::nat list) @ repeat_word ([5, 1, 2, 0, 4, 3]::nat list) n @ ([5, 1, 2, 0, 4, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_3 target_word[symmetric]]])
qed

lemma six_phase_3_zero:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) 0 @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) 0 @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 4, 1, 3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_4:
  "emit_step six_digit 0 (repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_4:
  "emit_step six_digit 0 (repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) = (0, repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_4_positive:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0]::nat list) = (0, ([3, 0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, (([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_4])
  have part2: "emit_step six_digit 0 ([4, 3, 5, 1, 2, 0, 4]::nat list) = (2, ([0, 5, 4, 5, 0, 1, 0]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list)) = (2, ((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 2 ([3, 1, 4, 2, 4, 1]::nat list) = (0, ([5, 4, 0, 2, 1, 5]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list)) @ ([3, 1, 4, 2, 4, 1]::nat list)) = (0, (((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0]::nat list)) @ ([5, 4, 0, 2, 1, 5]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list)) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) = (0, ((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0]::nat list)) @ ([5, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_4])
  have part5: "emit_step six_digit 0 ([3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list)) @ ([3, 1, 4, 2, 4, 1]::nat list)) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0]::nat list)) @ ([5, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n) @ ([3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @
       repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0]::nat list)) @ ([5, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n) @ ([3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n @ (4 # 5 # 0 # 1 # 0 # 5 # tail) =
      (4 # 5 # 0 # 1 # 0 # 5 # (repeat_word [4, 5, 0, 1, 0, 5] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n @ (4 # 5 # 0 # 1 # 0 # 5 # tail) =
      (4 # 5 # 0 # 1 # 0 # 5 # (repeat_word [4, 5, 0, 1, 0, 5] n @ tail))"
      using repeat_word_snoc_tail[of "([4, 5, 0, 1, 0, 5]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0]::nat list)) @ ([5, 4, 0, 2, 1, 5]::nat list)) @ repeat_word ([3, 4, 0, 2, 1, 5]::nat list) n) @ ([3, 4, 0, 2, 1, 5, 3, 4]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3]::nat list) @ repeat_word ([5, 1, 2, 0, 4, 3]::nat list) n @ ([5, 1, 2, 0, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) (Suc n) @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3]::nat list) @ repeat_word ([5, 1, 2, 0, 4, 3]::nat list) n @ ([5, 1, 2, 0, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_4 target_word[symmetric]]])
qed

lemma six_phase_4_zero:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) 0 @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) 0 @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0, 4, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 0, 5, 4, 5, 0, 1, 0, 5, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_5:
  "emit_step six_digit 0 (repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_5:
  "emit_step six_digit 2 (repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n) = (2, repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_5_positive:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) (Suc n) @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0]::nat list) = (0, ([3, 0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, (([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_5])
  have part2: "emit_step six_digit 0 ([4, 3, 5, 1, 2, 0]::nat list) = (0, ([0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) = (0, ((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 0 ([4, 5, 0, 1, 0, 5]::nat list) = (2, ([0, 5, 2, 3, 0, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) @ ([4, 5, 0, 1, 0, 5]::nat list)) = (2, (((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 5, 2, 3, 0, 3]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) @ ([4, 5, 0, 1, 0, 5]::nat list)) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n) = (2, ((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_5])
  have part5: "emit_step six_digit 2 ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0]::nat list)) @ ([4, 5, 0, 1, 0, 5]::nat list)) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n) @ ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @
       repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n) @ ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([5, 0, 1, 0, 5, 4]::nat list) n @ (5 # 0 # 1 # 0 # 5 # 4 # tail) =
      (5 # 0 # 1 # 0 # 5 # 4 # (repeat_word [5, 0, 1, 0, 5, 4] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([5, 0, 1, 0, 5, 4]::nat list) n @ (5 # 0 # 1 # 0 # 5 # 4 # tail) =
      (5 # 0 # 1 # 0 # 5 # 4 # (repeat_word [5, 0, 1, 0, 5, 4] n @ tail))"
      using repeat_word_snoc_tail[of "([5, 0, 1, 0, 5, 4]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1]::nat list)) @ ([0, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n) @ ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2]::nat list) @ repeat_word ([3, 0, 3, 2, 5, 2]::nat list) n @ ([3, 0, 3, 2, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) (Suc n) @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) n @ ([5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2]::nat list) @ repeat_word ([3, 0, 3, 2, 5, 2]::nat list) n @ ([3, 0, 3, 2, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_5 target_word[symmetric]]])
qed

lemma six_phase_5_zero:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) 0 @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) 0 @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 0, 5, 4, 5, 0, 1, 0, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

ML \<open>
  val checked = @{thms six_physical_emitted_one six_physical_known emit_step_join six_seed_step_0 six_seed_step_1 six_seed_step_2 six_seed_step_3 six_seed_step_4 six_seed_step_5 six_seed_step_6 six_seed_step_7 six_seed_step_8 six_seed_step_9 six_seed_step_10 six_seed_step_11 six_digit_0_0 six_digit_0_1 six_digit_0_2 six_digit_0_3 six_digit_0_4 six_digit_0_5 six_digit_1_0 six_digit_1_1 six_digit_1_2 six_digit_1_3 six_digit_1_4 six_digit_1_5 six_digit_2_0 six_digit_2_1 six_digit_2_2 six_digit_2_3 six_digit_2_4 six_digit_2_5 six_lsd_value_append emit_step_length six_emit_arithmetic six_drop_leading_zero_value six_physical_numeric repeat_word_snoc repeat_word_snoc_tail rev_repeat_word six_iter_numeral six_seed_entry_12 six_left_carry_0 six_left_carry_1 six_left_carry_2 six_left_carry_3 six_left_carry_4 six_left_carry_5 six_right_carry_0 six_right_carry_1 six_right_carry_2 six_right_carry_3 six_right_carry_4 six_right_carry_5 six_phase_0_zero six_phase_0_positive six_phase_1_zero six_phase_1_positive six_phase_2_zero six_phase_2_positive six_phase_3_zero six_phase_3_positive six_phase_4_zero six_phase_4_positive six_phase_5_zero six_phase_5_positive};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Even reversal theorem depends on an oracle or skipped proof";
\<close>

end
