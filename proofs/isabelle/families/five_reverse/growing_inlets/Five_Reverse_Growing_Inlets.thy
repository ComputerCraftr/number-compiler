theory Five_Reverse_Growing_Inlets
  imports Five_Reverse_Ordered_Width_Source.Five_Reverse_Ordered_Width_Source
begin

text \<open>The inlet-independent rule applies only when the unpadded border
already grows at inlet zero. Non-growing and source-admission cases remain
with their existing guards.\<close>

lemma five_growing_inlet_div10:
  fixes n inlet :: nat
  assumes "inlet < 5"
  shows "(5*n+inlet) div 10 = (5*n) div 10"
proof -
  have part: "(5*n+inlet) div 5 = n"
    using assms by (simp add: add.commute)
  have ten: "(10::nat) = 5*2" by simp
  have left: "(5*n+inlet) div 10 = n div 2"
    using part by (subst ten, subst div_mult2_eq, simp only: part)
  have right: "(5*n) div 10 = n div 2"
    by (subst ten, subst div_mult2_eq, simp)
  show ?thesis using left right by simp
qed

lemma five_growing_border_inlet:
  fixes head tail inlet :: nat
  assumes head: "100 \<le> head" "head \<le> 999"
    and tail: "tail \<le> 999" and inlet: "inlet < 5"
    and growth: "1000 \<le> 5 * decimal_reverse_block3 tail"
  shows "five_reverse_guarded_border_action head tail inlet =
    five_reverse_guarded_border_action head tail 0"
proof -
  have within: "inlet \<le> 4" using inlet by arith
  have enough: "100 \<le> 5 * decimal_reverse_block3 tail + inlet" using growth by arith
  have grows: "1000 \<le> 5 * decimal_reverse_block3 tail + inlet" using growth by arith
  have quotient: "(5 * decimal_reverse_block3 tail + inlet) div 10 =
      (5 * decimal_reverse_block3 tail) div 10"
    by (rule five_growing_inlet_div10[OF inlet])
  have zero_enough: "100 \<le> 5 * decimal_reverse_block3 tail" using growth by arith
  show ?thesis using head tail within growth enough grows zero_enough quotient
    by (simp add: five_reverse_guarded_border_action_def Let_def)
qed

theorem five_two_growing_inlets:
  fixes head tail middle_head middle_tail out_head out_tail first second :: nat
  assumes head: "100 \<le> head" "head \<le> 999" and tail: "tail \<le> 999"
    and first_growth: "1000 \<le> 5 * decimal_reverse_block3 tail"
    and first_zero: "five_reverse_guarded_border_action head tail 0 =
      Some ((middle_head, middle_tail), 1)"
    and middle: "100 \<le> middle_head" "middle_head \<le> 999" "middle_tail \<le> 999"
    and second_growth: "1000 \<le> 5 * decimal_reverse_block3 middle_tail"
    and second_zero: "five_reverse_guarded_border_action middle_head middle_tail 0 =
      Some ((out_head, out_tail), 1)"
    and ports: "first < 5" "second < 5"
  shows "five_ordered_two_inlets head tail first second = Some ((out_head, out_tail), (1,1))"
proof -
  have first: "five_reverse_guarded_border_action head tail first = Some ((middle_head, middle_tail), 1)"
    using five_growing_border_inlet[OF head tail ports(1) first_growth] first_zero by simp
  have second: "five_reverse_guarded_border_action middle_head middle_tail second =
      Some ((out_head, out_tail), 1)"
    using five_growing_border_inlet[OF middle(1,2,3) ports(2) second_growth] second_zero by simp
  show ?thesis unfolding five_ordered_two_inlets_def by (simp only: first second option.case prod.case)
qed

ML \<open>
  val checked = @{thms five_growing_inlet_div10 five_growing_border_inlet five_two_growing_inlets};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted growing inlet law";
\<close>

end
