theory Rule90_Physical_Entry
  imports Rule90_Source_Bridge.Rule90_Entry
    Even_Radix_Finite_Word.Even_Radix_Finite_Word
begin

text \<open>The physical word here is the existing finite-word owner, in
least-significant-first order. The entry ends at tick 2*m. This theorem does
not identify Python execution or assert any later Rule 90 evolution.\<close>

lemma rule90_single_digit_reverse_scan:
  "even_owner_reverse_scan b 0 [x] = x"
  by simp

lemma rule90_single_digit_word_step:
  assumes positive: "0 < x" and inside: "2*x < b"
  shows "even_word_reflected_step b 2 [x] = [2*x]"
  using positive inside
  by (simp add: even_word_reflected_step_def even_high_trim_def Let_def mod_less div_less)

lemma rule90_single_digit_step_value:
  assumes positive: "0 < x"
  shows "even_word_value b (even_word_reflected_step b 2 [x]) = 2*x"
proof -
  have canonical: "even_high_trim [x] = [x]"
    using positive by (simp add: even_high_trim_def Let_def)
  show ?thesis
    using even_word_reflected_step_owner_equation[OF canonical, where b=b and m=2]
    by (simp add: rule90_single_digit_reverse_scan)
qed

lemma rule90_physical_entry_singletons:
  assumes m: "m \<ge> 2" and tick: "i < 2*m"
  shows "((even_word_reflected_step (rule90_entry_base m) 2) ^^ i) [1] = [2^i]"
  using tick
proof (induction i)
  case 0
  then show ?case by simp
next
  case (Suc i)
  have prior: "i < 2*m" using Suc.prems by linarith
  have single: "((even_word_reflected_step (rule90_entry_base m) 2) ^^ i) [1] = [2^i]"
    by (rule Suc.IH[OF prior])
  have inside: "2*2^i < rule90_entry_base m"
    using rule90_entry_power_is_one_digit[OF m Suc.prems] by (simp add: power_Suc mult.commute)
  have step: "even_word_reflected_step (rule90_entry_base m) 2 [2^i] = [2*2^i]"
    by (rule rule90_single_digit_word_step[OF _ inside]) simp
  show ?case using single step by (simp add: power_Suc mult.commute)
qed

lemma rule90_physical_seed_one_entry:
  assumes m: "m \<ge> 2" and tick: "i \<le> 2*m"
  shows "even_word_value (rule90_entry_base m)
    (((even_word_reflected_step (rule90_entry_base m) 2) ^^ i) [1]) = 2^i"
proof (cases i)
  case 0
  then show ?thesis by simp
next
  case (Suc j)
  have before: "j < 2*m" using tick Suc by linarith
  have prior: "((even_word_reflected_step (rule90_entry_base m) 2) ^^ j) [1] = [2^j]"
    by (rule rule90_physical_entry_singletons[OF m before])
  show ?thesis using rule90_single_digit_step_value[of "2^j" "rule90_entry_base m"] prior Suc
    by (simp add: power_Suc mult.commute)
qed

lemma rule90_physical_seed_one_entry_tick:
  assumes "m \<ge> 2"
  shows "even_word_value (rule90_entry_base m)
    (((even_word_reflected_step (rule90_entry_base m) 2) ^^ (2*m)) [1]) =
    rule90_entry_base m + rule90_entry_q m + 1"
proof -
  have "even_word_value (rule90_entry_base m)
      (((even_word_reflected_step (rule90_entry_base m) 2) ^^ (2*m)) [1]) = 2^(2*m)"
    by (rule rule90_physical_seed_one_entry[OF assms order_refl])
  also have "... = 4^m" by (simp add: power_mult)
  also have "... = rule90_entry_base m + rule90_entry_q m + 1"
    using rule90_entry_q_identity[of m] by (simp add: rule90_entry_base_def algebra_simps)
  finally show ?thesis .
qed

ML \<open>
 val checked = @{thms
   rule90_single_digit_reverse_scan
   rule90_single_digit_word_step
   rule90_single_digit_step_value
   rule90_physical_entry_singletons
   rule90_physical_seed_one_entry
   rule90_physical_seed_one_entry_tick};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
