theory Five_Reverse_Prefix_Guard
  imports Five_Reverse.Five_Reverse Prefix_Effect_Core.Prefix_Effect
begin

text \<open>The source decomposition, intermediate physical width and actual
carry bounds remain explicit premises. The two-state induction is a conditional
closure law, not an assertion that a finite source stays captured forever.\<close>

lemma five_prefix_multiply_split:
  fixes n high low place carry rest :: nat
  assumes "n = high * place + low"
      and "5 * low = carry * place + rest"
  shows "5 * n = (5 * high + carry) * place + rest"
  using assms by (simp add: algebra_simps)

lemma five_prefix_two_width_effect:
  fixes a b :: int
  shows "prefix_summary id [a,b] = (a+b, min (min 0 a) (a + min 0 b))"
  using prefix_summary_append[of id "[a]" "[b]"]
  by (simp add: Let_def)

lemma five_prefix_even_head_units:
  fixes head :: nat
  assumes "head = 2 \<or> head = 4"
  shows "(5 * head) mod 10 = 0"
  using assms by auto

lemma five_prefix_physical_width_refusals:
  "five_reverse_step 10500 = 2505 \<and>
   five_reverse_step 2505 = 25260 \<and>
   five_reverse_step 11000 = 55 \<and>
   five_reverse_step 55 = 275"
  by (simp add: five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps)

lemma five_prefix_physical_continuation_example:
  "five_reverse_step 2580003 = 15004260 \<and>
   five_reverse_step 15004260 = 31200255 \<and>
   five_reverse_step 31200255 = 276001065 \<and>
   five_reverse_step 276001065 = 2800503360"
  by (simp add: five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps)

fun prefix_guard_walk :: "('a \<Rightarrow> 'b \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'b list \<Rightarrow> 'a" where
  "prefix_guard_walk advance source [] = source"
| "prefix_guard_walk advance source (port # ports) =
    prefix_guard_walk advance (advance source port) ports"

lemma five_prefix_conditional_alternation:
  assumes a_to_b: "\<And>x port. x \<in> A \<Longrightarrow> advance x port \<in> B"
      and b_to_a: "\<And>x port. x \<in> B \<Longrightarrow> advance x port \<in> A"
  shows "(x \<in> A \<longrightarrow>
      (if even (length ports) then prefix_guard_walk advance x ports \<in> A
       else prefix_guard_walk advance x ports \<in> B)) \<and>
    (x \<in> B \<longrightarrow>
      (if even (length ports) then prefix_guard_walk advance x ports \<in> B
       else prefix_guard_walk advance x ports \<in> A))"
  using a_to_b b_to_a
  by (induction ports arbitrary: x) auto

ML \<open>
  val checked = @{thms five_prefix_multiply_split five_prefix_two_width_effect
    five_prefix_even_head_units
    five_prefix_physical_width_refusals five_prefix_physical_continuation_example
    five_prefix_conditional_alternation};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Five-reverse prefix guard depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped five-reverse prefix guard proof" else ();
\<close>

end
