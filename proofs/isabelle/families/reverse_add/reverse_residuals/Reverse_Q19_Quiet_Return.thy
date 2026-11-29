theory Reverse_Q19_Quiet_Return
  imports Reverse_Q19_Birth_Aperture
begin

text \<open>A single authenticated quiet predecessor window supplies the
ordered inlets after the following birth. The theorem does not predict that
the two width guards hold or that any later return exists.\<close>

theorem q19_issued_quiet_window_return:
  assumes valid: "valid_pair source"
      and prefix: "take 6 source = [8,10,4,4,4,4]"
      and quiet: "\<not> carry_out False source"
      and outer: "step source ! 0 = 17"
      and birth: "carry_out False (step source)"
  shows "carry_out False (rev (drop 2 (step (step source))))"
proof -
  have prefix_width: "length (take 6 source) = 6" using prefix by simp
  have width: "6 \<le> length source" using prefix_width by simp
  have n0: "source!0 = 8" and n1: "source!1 = 10"
    and n2: "source!2 = 4" and n3: "source!3 = 4"
    and n4: "source!4 = 4" and n5: "source!5 = 4"
    using arg_cong[OF prefix, of "\<lambda>xs. xs!0"]
      arg_cong[OF prefix, of "\<lambda>xs. xs!1"]
      arg_cong[OF prefix, of "\<lambda>xs. xs!2"]
      arg_cong[OF prefix, of "\<lambda>xs. xs!3"]
      arg_cong[OF prefix, of "\<lambda>xs. xs!4"]
      arg_cong[OF prefix, of "\<lambda>xs. xs!5"] by simp_all
  have t1: "take 1 source = [8]" and t2: "take 2 source = [8,10]"
    and t3: "take 3 source = [8,10,4]" and t4: "take 4 source = [8,10,4,4]"
    using arg_cong[OF prefix, of "take 1"] arg_cong[OF prefix, of "take 2"]
      arg_cong[OF prefix, of "take 3"] arg_cong[OF prefix, of "take 4"] by simp_all
  have right2: "carry_out False (rev (drop 2 source)) = False"
    using q19_bi_reverse_drop_carry[of 2 source] width n2 by (simp add: domain_def)
  have right3: "carry_out False (rev (drop 3 source)) = False"
    using q19_bi_reverse_drop_carry[of 3 source] width n3 by (simp add: domain_def)
  have right4: "carry_out False (rev (drop 4 source)) = False"
    using q19_bi_reverse_drop_carry[of 4 source] width n4 by (simp add: domain_def)
  have right5: "carry_out False (rev (drop 5 source)) = False"
    using q19_bi_reverse_drop_carry[of 5 source] width n5 by (simp add: domain_def)
  have left1: "carry_out False (take 1 source) = False"
    using t1 by (simp add: carry_out_def domain_def)
  have left2: "carry_out False (take 2 source) = True"
    using t2 by (simp add: carry_out_def domain_def)
  have left3: "carry_out False (take 3 source) = False"
    using t3 by (simp add: carry_out_def domain_def)
  have left4: "carry_out False (take 4 source) = False"
    using t4 by (simp add: carry_out_def domain_def)
  have eq1: "Suc (1::nat) = 2" by arith
  have eq2: "Suc (2::nat) = 3" by arith
  have eq3: "Suc (3::nat) = 4" by arith
  have eq4: "Suc (4::nat) = 5" by arith
  have rr1: "carry_out False (rev (drop (Suc 1) source)) = False" using right2 by (simp only: eq1)
  have rr2: "carry_out False (rev (drop (Suc 2) source)) = False" using right3 by (simp only: eq2)
  have rr3: "carry_out False (rev (drop (Suc 3) source)) = False" using right4 by (simp only: eq3)
  have rr4: "carry_out False (rev (drop (Suc 4) source)) = False" using right5 by (simp only: eq4)
  have one: "step source ! 1 = 0"
    using q19_mixed_actual_source_cell[OF valid, of 1] width
    by (simp only: n1 quiet left1 rr1 q19_mixed_digit_def if_False; simp)
  have two: "step source ! 2 = 9"
    using q19_mixed_actual_source_cell[OF valid, of 2] width
    by (simp only: n2 quiet left2 rr2 q19_mixed_digit_def if_False; simp)
  have three: "step source ! 3 = 8"
    using q19_mixed_actual_source_cell[OF valid] width
    by (simp only: n3 quiet left3 rr3 q19_mixed_digit_def if_False; simp)
  have four: "step source ! 4 = 8"
    using q19_mixed_actual_source_cell[OF valid, of 4] width
    by (simp only: n4 quiet left4 rr4 q19_mixed_digit_def if_False; simp)
  have target_width: "6 \<le> length (step source)"
    using width quiet by (simp add: length_digits_exact)
  have p2: "take 2 (step source) = [17,0]"
  proof (rule nth_equalityI)
    show "length (take 2 (step source)) = length [17,0]"
      using target_width by simp
    fix i assume "i < length (take 2 (step source))"
    then have "i = 0 \<or> i = 1" by auto
    then show "take 2 (step source) ! i = [17,0] ! i"
      using outer one target_width by (auto simp: nth_take)
  qed
  have p3: "take 3 (drop 2 (step source)) = [9,8,8]"
  proof (rule nth_equalityI)
    show "length (take 3 (drop 2 (step source))) = length [9,8,8]"
      using target_width by simp
    fix i assume "i < length (take 3 (drop 2 (step source)))"
    then have "i = 0 \<or> i = 1 \<or> i = 2" by auto
    then show "take 3 (drop 2 (step source)) ! i = [9,8,8] ! i"
      using two three four target_width by (auto simp: nth_take nth_drop)
  qed
  have valid2: "valid_pair (step source)" by (rule valid_pair_successor[OF valid])
  have l: "bi_zero (foldl q19_bi_step (q19_bi_initial 0) (take 3 (drop 2 (step source)))) = BI_One"
    by (simp add: p3 q19_bi_initial_def q19_bi_step_def q19_bi_bit_def q19_bi_domain_def domain_def Let_def)
  have r: "bi_one (foldl q19_bi_step (q19_bi_initial 0) (take 3 (drop 2 (step source)))) = BI_One"
    by (simp add: p3 q19_bi_initial_def q19_bi_step_def q19_bi_bit_def q19_bi_domain_def domain_def Let_def)
  show ?thesis using q19_bi_physical_aperture_singleton[OF valid2 birth p2 _ l r]
    target_width by simp
qed

text \<open>The retained six-cell window belongs to the first successor of
the same issued source.  Its conclusion is the two-cell inlet after the
next quiet and birth, not an inlet at the six-cell cut.\<close>

corollary q19_issued_source_quiet_return:
  assumes valid: "valid_pair source"
      and prefix: "take 6 (step source) = [8,10,4,4,4,4]"
      and quiet: "\<not> carry_out False (step source)"
      and outer: "step (step source) ! 0 = 17"
      and birth: "carry_out False (step (step source))"
  shows "carry_out False (rev (drop 2 (step (step (step source)))))"
  using q19_issued_quiet_window_return[OF valid_pair_successor[OF valid]
      prefix quiet outer birth] .

ML \<open>
  val checked = @{thms q19_issued_quiet_window_return q19_issued_source_quiet_return};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Q19 quiet return depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "Q19 quiet return has skipped proofs" else ();
\<close>

end
