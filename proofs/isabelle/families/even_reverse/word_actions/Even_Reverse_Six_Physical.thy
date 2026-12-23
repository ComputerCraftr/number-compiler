theory Even_Reverse_Six_Physical
  imports Even_Reverse_Six_Physical_Base
begin

lemma six_left_carry_6:
  "emit_step six_digit 0 (repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_6:
  "emit_step six_digit 2 (repeat_word ([5, 0, 1, 0, 5, 4]::nat list) n) = (2, repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_6_positive:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) (Suc n) @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0]::nat list) = (0, ([3, 3, 1, 4, 2, 4, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, (([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_6])
  have part2: "emit_step six_digit 0 ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) = (1, ([3, 1, 4, 2, 4, 1, 3, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list)) = (1, ((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 1 ([5, 0, 1, 0, 5, 4]::nat list) = (2, ([4, 2, 3, 0, 3, 2]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list)) @ ([5, 0, 1, 0, 5, 4]::nat list)) = (2, (((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1]::nat list)) @ ([4, 2, 3, 0, 3, 2]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list)) @ ([5, 0, 1, 0, 5, 4]::nat list)) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) n) = (2, ((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1]::nat list)) @ ([4, 2, 3, 0, 3, 2]::nat list)) @ repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_6])
  have part5: "emit_step six_digit 2 ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list)) @ ([5, 0, 1, 0, 5, 4]::nat list)) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) n) @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1]::nat list)) @ ([4, 2, 3, 0, 3, 2]::nat list)) @ repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n) @ ([5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @
       repeat_word ([5, 0, 1, 0, 5, 4]::nat list) (Suc n) @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1]::nat list)) @ ([4, 2, 3, 0, 3, 2]::nat list)) @ repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n) @ ([5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ (2 # 4 # 1 # 3 # 1 # 4 # tail) =
      (2 # 4 # 1 # 3 # 1 # 4 # (repeat_word [2, 4, 1, 3, 1, 4] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ (2 # 4 # 1 # 3 # 1 # 4 # tail) =
      (2 # 4 # 1 # 3 # 1 # 4 # (repeat_word [2, 4, 1, 3, 1, 4] n @ tail))"
      using repeat_word_snoc_tail[of "([2, 4, 1, 3, 1, 4]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1]::nat list)) @ ([4, 2, 3, 0, 3, 2]::nat list)) @ repeat_word ([5, 2, 3, 0, 3, 2]::nat list) n) @ ([5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5]::nat list) @ repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n @ ([2, 3, 0, 3, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) (Suc n) @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5]::nat list) @ repeat_word ([2, 3, 0, 3, 2, 5]::nat list) n @ ([2, 3, 0, 3, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_6 target_word[symmetric]]])
qed

lemma six_phase_6_zero:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) 0 @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) 0 @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_7:
  "emit_step six_digit 0 (repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_7:
  "emit_step six_digit 2 (repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n) = (2, repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_7_positive:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) (Suc n) @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0]::nat list) = (0, ([3, 3, 1, 4, 2, 4, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, (([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_7])
  have part2: "emit_step six_digit 0 ([3, 2, 5, 2, 3, 0, 3]::nat list) = (1, ([3, 1, 4, 2, 4, 1, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list)) = (1, ((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 1 ([2, 4, 1, 3, 1, 4]::nat list) = (2, ([1, 1, 5, 3, 4, 0]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list)) @ ([2, 4, 1, 3, 1, 4]::nat list)) = (2, (((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3]::nat list)) @ ([1, 1, 5, 3, 4, 0]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list)) @ ([2, 4, 1, 3, 1, 4]::nat list)) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n) = (2, ((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3]::nat list)) @ ([1, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_7])
  have part5: "emit_step six_digit 2 ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list)) @ ([2, 4, 1, 3, 1, 4]::nat list)) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3]::nat list)) @ ([1, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n) @ ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @
       repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3]::nat list)) @ ([1, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n) @ ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([1, 3, 1, 4, 2, 4]::nat list) n @ (1 # 3 # 1 # 4 # 2 # 4 # tail) =
      (1 # 3 # 1 # 4 # 2 # 4 # (repeat_word [1, 3, 1, 4, 2, 4] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([1, 3, 1, 4, 2, 4]::nat list) n @ (1 # 3 # 1 # 4 # 2 # 4 # tail) =
      (1 # 3 # 1 # 4 # 2 # 4 # (repeat_word [1, 3, 1, 4, 2, 4] n @ tail))"
      using repeat_word_snoc_tail[of "([1, 3, 1, 4, 2, 4]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3]::nat list)) @ ([1, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n) @ ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2]::nat list) @ repeat_word ([0, 4, 3, 5, 1, 2]::nat list) n @ ([0, 4, 3, 5, 1, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) (Suc n) @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) n @ ([1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2]::nat list) @ repeat_word ([0, 4, 3, 5, 1, 2]::nat list) n @ ([0, 4, 3, 5, 1, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_7 target_word[symmetric]]])
qed

lemma six_phase_7_zero:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) 0 @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) 0 @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0, 3, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 4, 1, 3, 1, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_8:
  "emit_step six_digit 0 (repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_8:
  "emit_step six_digit 2 (repeat_word ([1, 3, 1, 4, 2, 4]::nat list) n) = (2, repeat_word ([5, 3, 4, 0, 2, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_8_positive:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) (Suc n) @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) (Suc n) @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0]::nat list) = (0, ([3, 0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, (([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_8])
  have part2: "emit_step six_digit 0 ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) = (0, ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list)) = (0, ((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 0 ([1, 3, 1, 4, 2, 4]::nat list) = (2, ([3, 3, 4, 0, 2, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list)) @ ([1, 3, 1, 4, 2, 4]::nat list)) = (2, (((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5]::nat list)) @ ([3, 3, 4, 0, 2, 1]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list)) @ ([1, 3, 1, 4, 2, 4]::nat list)) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) n) = (2, ((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5]::nat list)) @ ([3, 3, 4, 0, 2, 1]::nat list)) @ repeat_word ([5, 3, 4, 0, 2, 1]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_8])
  have part5: "emit_step six_digit 2 ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list)) @ ([1, 3, 1, 4, 2, 4]::nat list)) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) n) @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5]::nat list)) @ ([3, 3, 4, 0, 2, 1]::nat list)) @ repeat_word ([5, 3, 4, 0, 2, 1]::nat list) n) @ ([5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @
       repeat_word ([1, 3, 1, 4, 2, 4]::nat list) (Suc n) @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5]::nat list)) @ ([3, 3, 4, 0, 2, 1]::nat list)) @ repeat_word ([5, 3, 4, 0, 2, 1]::nat list) n) @ ([5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([5, 4, 5, 0, 1, 0]::nat list) n @ (5 # 4 # 5 # 0 # 1 # 0 # tail) =
      (5 # 4 # 5 # 0 # 1 # 0 # (repeat_word [5, 4, 5, 0, 1, 0] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([5, 4, 5, 0, 1, 0]::nat list) n @ (5 # 4 # 5 # 0 # 1 # 0 # tail) =
      (5 # 4 # 5 # 0 # 1 # 0 # (repeat_word [5, 4, 5, 0, 1, 0] n @ tail))"
      using repeat_word_snoc_tail[of "([5, 4, 5, 0, 1, 0]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4, 5]::nat list)) @ ([3, 3, 4, 0, 2, 1]::nat list)) @ repeat_word ([5, 3, 4, 0, 2, 1]::nat list) n) @ ([5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5]::nat list) @ repeat_word ([1, 2, 0, 4, 3, 5]::nat list) n @ ([1, 2, 0, 4, 3, 3, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) (Suc n) @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) n @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) (Suc n) @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5]::nat list) @ repeat_word ([1, 2, 0, 4, 3, 5]::nat list) n @ ([1, 2, 0, 4, 3, 3, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_8 target_word[symmetric]]])
qed

lemma six_phase_8_zero:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) 0 @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) 0 @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 3, 3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_9:
  "emit_step six_digit 0 (repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_9:
  "emit_step six_digit 0 (repeat_word ([5, 4, 5, 0, 1, 0]::nat list) n) = (0, repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_9_positive:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) (Suc n) @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0]::nat list) = (0, ([3, 0, 5, 4, 5, 0, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) = (0, (([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_9])
  have part2: "emit_step six_digit 0 ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) = (1, ([0, 5, 4, 5, 0, 1, 0, 5, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list)) = (1, ((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 1 ([5, 4, 5, 0, 1, 0]::nat list) = (0, ([4, 2, 5, 2, 3, 0]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list)) @ ([5, 4, 5, 0, 1, 0]::nat list)) = (0, (((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4]::nat list)) @ ([4, 2, 5, 2, 3, 0]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list)) @ ([5, 4, 5, 0, 1, 0]::nat list)) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) n) = (0, ((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4]::nat list)) @ ([4, 2, 5, 2, 3, 0]::nat list)) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_9])
  have part5: "emit_step six_digit 0 ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list)) @ ([5, 4, 5, 0, 1, 0]::nat list)) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) n) @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4]::nat list)) @ ([4, 2, 5, 2, 3, 0]::nat list)) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @
       repeat_word ([5, 4, 5, 0, 1, 0]::nat list) (Suc n) @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4]::nat list)) @ ([4, 2, 5, 2, 3, 0]::nat list)) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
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
  have output_word: "1 # rev (((((([3, 0, 5, 4, 5, 0, 1]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) n) @ ([0, 5, 4, 5, 0, 1, 0, 5, 4]::nat list)) @ ([4, 2, 5, 2, 3, 0]::nat list)) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n @ ([0, 3, 2, 5, 2, 4, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc n) @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) (Suc n) @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 3, 2, 5, 2, 3]::nat list) n @ ([0, 3, 2, 5, 2, 4, 4, 5, 0, 1, 0, 5, 4, 5, 0]::nat list) @ repeat_word ([1, 0, 5, 4, 5, 0]::nat list) n @ ([1, 0, 5, 4, 5, 0, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_9 target_word[symmetric]]])
qed

lemma six_phase_9_zero:
  "six_physical (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 0 @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) 0 @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) 0 @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 4, 3, 5, 1, 2, 0, 4, 3, 3, 5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 0, 5, 4, 5, 0, 1, 0, 5, 4, 4, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_10:
  "emit_step six_digit 0 (repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_10:
  "emit_step six_digit 2 (repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n) = (2, repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_10_positive:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0]::nat list) = (0, ([3, 3, 1, 4, 2, 4, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, (([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_10])
  have part2: "emit_step six_digit 0 ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) = (2, ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list)) = (2, ((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 2 ([4, 5, 0, 1, 0, 5]::nat list) = (2, ([2, 5, 2, 3, 0, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list)) @ ([4, 5, 0, 1, 0, 5]::nat list)) = (2, (((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1]::nat list)) @ ([2, 5, 2, 3, 0, 3]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list)) @ ([4, 5, 0, 1, 0, 5]::nat list)) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n) = (2, ((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1]::nat list)) @ ([2, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_10])
  have part5: "emit_step six_digit 2 ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list)) @ ([4, 5, 0, 1, 0, 5]::nat list)) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1]::nat list)) @ ([2, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n) @ ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @
       repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1]::nat list)) @ ([2, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n) @ ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ (2 # 4 # 1 # 3 # 1 # 4 # tail) =
      (2 # 4 # 1 # 3 # 1 # 4 # (repeat_word [2, 4, 1, 3, 1, 4] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ (2 # 4 # 1 # 3 # 1 # 4 # tail) =
      (2 # 4 # 1 # 3 # 1 # 4 # (repeat_word [2, 4, 1, 3, 1, 4] n @ tail))"
      using repeat_word_snoc_tail[of "([2, 4, 1, 3, 1, 4]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1]::nat list)) @ ([2, 5, 2, 3, 0, 3]::nat list)) @ repeat_word ([2, 5, 2, 3, 0, 3]::nat list) n) @ ([2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2]::nat list) @ repeat_word ([3, 0, 3, 2, 5, 2]::nat list) n @ ([3, 0, 3, 2, 5, 2, 1, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) (Suc n) @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) = (([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2]::nat list) @ repeat_word ([3, 0, 3, 2, 5, 2]::nat list) n @ ([3, 0, 3, 2, 5, 2, 1, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_10 target_word[symmetric]]])
qed

lemma six_phase_10_zero:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) 0 @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) 0 @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 1, 2, 5, 2, 3, 0, 3, 2, 5, 2, 3]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed

lemma six_left_carry_11:
  "emit_step six_digit 0 (repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_right_carry_11:
  "emit_step six_digit 2 (repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n) = (2, repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n)"
  by (rule emit_step_fixed_block) (simp add: six_digit_def Let_def)

lemma six_phase_11_positive:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc (Suc n)) @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) (Suc (Suc n)) @ ([4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have h0: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0]::nat list) = (0, ([3, 3, 1, 4, 2, 4, 1]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h1: "emit_step six_digit 0 (([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) = (0, (([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n))"
    by (rule emit_step_join[OF h0 six_left_carry_11])
  have part2: "emit_step six_digit 0 ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) = (0, ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h2: "emit_step six_digit 0 ((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list)) = (0, ((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4]::nat list)))"
    by (rule emit_step_join[OF h1 part2])
  have part3: "emit_step six_digit 0 ([2, 4, 1, 3, 1, 4]::nat list) = (2, ([0, 1, 5, 3, 4, 0]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h3: "emit_step six_digit 0 (((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list)) @ ([2, 4, 1, 3, 1, 4]::nat list)) = (2, (((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4]::nat list)) @ ([0, 1, 5, 3, 4, 0]::nat list)))"
    by (rule emit_step_join[OF h2 part3])
  have h4: "emit_step six_digit 0 ((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list)) @ ([2, 4, 1, 3, 1, 4]::nat list)) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n) = (2, ((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4]::nat list)) @ ([0, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n))"
    by (rule emit_step_join[OF h3 six_right_carry_11])
  have part5: "emit_step six_digit 2 ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  have h5: "emit_step six_digit 0 (((((([1, 3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list)) @ ([2, 4, 1, 3, 1, 4]::nat list)) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4]::nat list)) @ ([0, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n) @ ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    by (rule emit_step_join[OF h4 part5])
  have emitted: "emit_step six_digit 0
      (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @
       repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (1, (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4]::nat list)) @ ([0, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n) @ ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)))"
    using h5 by (simp only: repeat_word.simps append_assoc append_Cons append_Nil)
  have commute: "\<And>tail. repeat_word ([4, 2, 4, 1, 3, 1]::nat list) n @ (4 # 2 # 4 # 1 # 3 # 1 # tail) =
      (4 # 2 # 4 # 1 # 3 # 1 # (repeat_word [4, 2, 4, 1, 3, 1] n @ tail))"
  proof -
    fix tail
    show "repeat_word ([4, 2, 4, 1, 3, 1]::nat list) n @ (4 # 2 # 4 # 1 # 3 # 1 # tail) =
      (4 # 2 # 4 # 1 # 3 # 1 # (repeat_word [4, 2, 4, 1, 3, 1] n @ tail))"
      using repeat_word_snoc_tail[of "([4, 2, 4, 1, 3, 1]::nat list)" n tail]
      by (simp only: append_Cons append_Nil)
  qed
  have output_word: "1 # rev (((((([3, 3, 1, 4, 2, 4, 1]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) n) @ ([3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4]::nat list)) @ ([0, 1, 5, 3, 4, 0]::nat list)) @ repeat_word ([2, 1, 5, 3, 4, 0]::nat list) n) @ ([2, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2]::nat list) @ repeat_word ([0, 4, 3, 5, 1, 2]::nat list) n @ ([0, 4, 3, 5, 1, 0, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: rev_append rev_repeat_word rev.simps append_assoc append_Cons append_Nil)
  have target_word: "(([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) (Suc (Suc n)) @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) (Suc (Suc n)) @ ([4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) n @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) n @ ([4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (simp only: repeat_word.simps append_assoc append_Cons append_Nil commute)
  have physical_seam: "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) (Suc n) @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) (Suc n) @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) = (([1, 4, 3, 5, 1, 2, 0, 4, 3, 5, 1, 2]::nat list) @ repeat_word ([0, 4, 3, 5, 1, 2]::nat list) n @ ([0, 4, 3, 5, 1, 0, 4, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3]::nat list) @ repeat_word ([1, 4, 2, 4, 1, 3]::nat list) n @ ([1, 4, 2, 4, 1, 3, 3]::nat list))"
    by (rule trans[OF six_physical_emitted_one[OF emitted] output_word])
  show ?thesis
    by (rule trans[OF physical_seam trans[OF six_seam_11 target_word[symmetric]]])
qed

lemma six_phase_11_zero:
  "six_physical (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) 0 @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) 0 @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list)) =
    (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) 1 @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) 1 @ ([4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have emitted: "emit_step six_digit 0 ([1, 3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1, 2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list) = (1, ([3, 3, 1, 4, 2, 4, 1, 3, 1, 4, 2, 4, 0, 1, 5, 3, 4, 0, 2, 1, 5, 3, 4]::nat list))"
    by (simp only: emit_step.simps six_digit_table Let_def case_prod_conv)
  show ?thesis using six_physical_known[OF emitted]
    by (simp only: repeat_word.simps append_Cons append_Nil Let_def rev.simps;
        simp)
qed


lemma six_iter_add:
  "six_iter (n + k) = (six_physical ^^ k) (six_iter n)"
  by (induction k) (simp_all add: add_Suc_right)

definition six_phase_zero_word :: "nat \<Rightarrow> nat list" where
  "six_phase_zero_word j = [1] @ repeat_word [4,3,5,1,2,0] j @ [4,3,5,1,0] @
    repeat_word [4,2,4,1,3,1] j @ [4,2,4,1,3,3]"

lemma funpow_twelve_explicit:
  "(f ^^ 12) x = f (f (f (f (f (f (f (f (f (f (f (f (x))))))))))))"
  by (simp add: numeral_eq_Suc funpow.simps)

lemma six_cycle_step_zero:
  "(six_physical ^^ 12) (six_phase_zero_word 0) = six_phase_zero_word 1"
  by (simp only: six_phase_zero_word_def funpow_twelve_explicit
      six_phase_0_zero six_phase_1_zero six_phase_2_zero six_phase_3_zero
      six_phase_4_zero six_phase_5_zero six_phase_6_zero six_phase_7_zero
      six_phase_8_zero six_phase_9_zero six_phase_10_zero six_phase_11_zero)

lemma six_cycle_step_positive:
  "(six_physical ^^ 12) (six_phase_zero_word (Suc n)) = six_phase_zero_word (Suc (Suc n))"
  by (simp only: six_phase_zero_word_def funpow_twelve_explicit
      six_phase_0_positive six_phase_1_positive six_phase_2_positive six_phase_3_positive
      six_phase_4_positive six_phase_5_positive six_phase_6_positive six_phase_7_positive
      six_phase_8_positive six_phase_9_positive six_phase_10_positive six_phase_11_positive)

lemma six_seed_cycle:
  "six_iter (12 + 12*j) = six_phase_zero_word j"
proof (induction j)
  case 0
  then show ?case by (simp add: six_phase_zero_word_def six_seed_entry_12)
next
  case (Suc j)
  have index: "12 + 12 * Suc j = (12 + 12*j) + 12" by simp
  show ?case
    apply (subst index)
    apply (subst six_iter_add)
    apply (subst Suc.IH)
    by (cases j) (simp_all only: six_cycle_step_zero six_cycle_step_positive One_nat_def)
qed

lemma six_seed_phase_0:
  "six_iter (12 + 12*j + 0) = (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) j @ ([4, 3, 5, 1, 0]::nat list) @ repeat_word ([4, 2, 4, 1, 3, 1]::nat list) j @ ([4, 2, 4, 1, 3, 3]::nat list))"
  by (simp only: add_0_right six_seed_cycle six_phase_zero_word_def)

lemma six_seed_phase_1:
  "six_iter (12 + 12*j + 1) = (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) j @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([0, 5, 4, 5, 0, 1]::nat list) j @ ([0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have step: "12 + 12*j + 1 = Suc (12 + 12*j + 0)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_0)
    by (cases j) (simp_all only: six_phase_0_zero six_phase_0_positive)
qed

lemma six_seed_phase_2:
  "six_iter (12 + 12*j + 2) = (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) j @ ([3, 2, 5, 2, 3]::nat list) @ repeat_word ([0, 1, 0, 5, 4, 5]::nat list) j @ ([0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have step: "12 + 12*j + 2 = Suc (12 + 12*j + 1)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_1)
    by (cases j) (simp_all only: six_phase_1_zero six_phase_1_positive)
qed

lemma six_seed_phase_3:
  "six_iter (12 + 12*j + 3) = (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) j @ ([3, 2, 5, 2, 3, 0]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) j @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have step: "12 + 12*j + 3 = Suc (12 + 12*j + 2)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_2)
    by (cases j) (simp_all only: six_phase_2_zero six_phase_2_positive)
qed

lemma six_seed_phase_4:
  "six_iter (12 + 12*j + 4) = (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) j @ ([4, 3, 5, 1, 2, 0, 4]::nat list) @ repeat_word ([3, 1, 4, 2, 4, 1]::nat list) j @ ([3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have step: "12 + 12*j + 4 = Suc (12 + 12*j + 3)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_3)
    by (cases j) (simp_all only: six_phase_3_zero six_phase_3_positive)
qed

lemma six_seed_phase_5:
  "six_iter (12 + 12*j + 5) = (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) j @ ([4, 3, 5, 1, 2, 0]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) j @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have step: "12 + 12*j + 5 = Suc (12 + 12*j + 4)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_4)
    by (cases j) (simp_all only: six_phase_4_zero six_phase_4_positive)
qed

lemma six_seed_phase_6:
  "six_iter (12 + 12*j + 6) = (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) j @ ([3, 2, 5, 2, 3, 0, 3, 2]::nat list) @ repeat_word ([5, 0, 1, 0, 5, 4]::nat list) j @ ([5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have step: "12 + 12*j + 6 = Suc (12 + 12*j + 5)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_5)
    by (cases j) (simp_all only: six_phase_5_zero six_phase_5_positive)
qed

lemma six_seed_phase_7:
  "six_iter (12 + 12*j + 7) = (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) j @ ([3, 2, 5, 2, 3, 0, 3]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) j @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have step: "12 + 12*j + 7 = Suc (12 + 12*j + 6)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_6)
    by (cases j) (simp_all only: six_phase_6_zero six_phase_6_positive)
qed

lemma six_seed_phase_8:
  "six_iter (12 + 12*j + 8) = (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) j @ ([4, 3, 5, 1, 2, 0, 4, 3, 5, 1]::nat list) @ repeat_word ([1, 3, 1, 4, 2, 4]::nat list) j @ ([1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have step: "12 + 12*j + 8 = Suc (12 + 12*j + 7)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_7)
    by (cases j) (simp_all only: six_phase_7_zero six_phase_7_positive)
qed

lemma six_seed_phase_9:
  "six_iter (12 + 12*j + 9) = (([1]::nat list) @ repeat_word ([4, 3, 5, 1, 2, 0]::nat list) j @ ([4, 3, 5, 1, 2, 0, 4, 3, 3]::nat list) @ repeat_word ([5, 4, 5, 0, 1, 0]::nat list) j @ ([5, 4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have step: "12 + 12*j + 9 = Suc (12 + 12*j + 8)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_8)
    by (cases j) (simp_all only: six_phase_8_zero six_phase_8_positive)
qed

lemma six_seed_phase_10:
  "six_iter (12 + 12*j + 10) = (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) j @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 4]::nat list) @ repeat_word ([4, 5, 0, 1, 0, 5]::nat list) j @ ([4, 5, 0, 1, 0, 5, 4, 5, 0, 3]::nat list))"
proof -
  have step: "12 + 12*j + 10 = Suc (12 + 12*j + 9)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_9)
    by (cases j) (simp_all only: six_phase_9_zero six_phase_9_positive)
qed

lemma six_seed_phase_11:
  "six_iter (12 + 12*j + 11) = (([1]::nat list) @ repeat_word ([3, 2, 5, 2, 3, 0]::nat list) j @ ([3, 2, 5, 2, 3, 0, 3, 2, 5, 2, 1]::nat list) @ repeat_word ([2, 4, 1, 3, 1, 4]::nat list) j @ ([2, 4, 1, 3, 1, 4, 2, 4, 1, 3, 3]::nat list))"
proof -
  have step: "12 + 12*j + 11 = Suc (12 + 12*j + 10)" by simp
  show ?thesis
    apply (subst step)
    apply (subst six_iter.simps(2))
    apply (subst six_seed_phase_10)
    by (cases j) (simp_all only: six_phase_10_zero six_phase_10_positive)
qed


ML \<open>
  val checked = @{thms six_iter_add funpow_twelve_explicit six_cycle_step_zero six_cycle_step_positive six_seed_cycle six_left_carry_6 six_left_carry_7 six_left_carry_8 six_left_carry_9 six_left_carry_10 six_left_carry_11 six_right_carry_6 six_right_carry_7 six_right_carry_8 six_right_carry_9 six_right_carry_10 six_right_carry_11 six_phase_6_zero six_phase_6_positive six_phase_7_zero six_phase_7_positive six_phase_8_zero six_phase_8_positive six_phase_9_zero six_phase_9_positive six_phase_10_zero six_phase_10_positive six_phase_11_zero six_phase_11_positive six_seed_phase_0 six_seed_phase_1 six_seed_phase_2 six_seed_phase_3 six_seed_phase_4 six_seed_phase_5 six_seed_phase_6 six_seed_phase_7 six_seed_phase_8 six_seed_phase_9 six_seed_phase_10 six_seed_phase_11};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Even reversal theorem depends on an oracle or skipped proof";
\<close>

end
