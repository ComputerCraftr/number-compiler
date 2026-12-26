theory Five_Reverse_Zero_Strip_Reblock
  imports Five_Reverse_Ordered_Width_Source.Five_Reverse_Ordered_Width_Source
begin

text \<open>One physical trailing zero removes a digit from the low chart.
The newly exposed digit is taken from the source, not inferred from the
old three-digit tail. This lemma does not issue a future inlet or a repeated
continuation.\<close>

theorem five_one_zero_reblock:
  fixes source n :: nat
  assumes source: "source = 10*n" and positive: "0 < n"
    and normalized: "n mod 10 \<noteq> 0"
  shows "source mod 10 = 0"
    "n mod 10 \<noteq> 0"
    "n mod 1000 = (source mod 1000) div 10 + 100*((source div 1000) mod 10)"
    "five_reverse_step source = five_reverse_step n"
proof -
  have thousand: "(1000::nat) = 10*100" by simp
  have tail: "source mod 1000 = 10*(n mod 100)"
    using mod_mult_mult1[of 10 n 100] by (simp add: source)
  have quotient: "source div 1000 = n div 100"
    unfolding source thousand by simp
  have split: "n mod 1000 = 100*(n div 100 mod 10) + n mod 100"
    using mod_mult2_eq[of n 100 10] by simp
  show "source mod 10 = 0" by (simp add: source)
  show "n mod 10 \<noteq> 0" by (rule normalized)
  show "n mod 1000 = (source mod 1000) div 10 + 100*((source div 1000) mod 10)"
    using split tail quotient by (simp add: add.commute)
  show "five_reverse_step source = five_reverse_step n"
    using five_decimal_reverse_trailing_zeros[OF positive, of 1]
    by (simp add: source five_reverse_step_def)
qed

lemma five_one_zero_exposed_digit_controls:
  "(2800503360::nat) mod 1000 = 360"
  "(2800509360::nat) mod 1000 = 360"
  "((2800503360::nat) div 1000) mod 10 = 3"
  "((2800509360::nat) div 1000) mod 10 = 9"
  "((2800503360::nat) div 10) mod 1000 = 336"
  "((2800509360::nat) div 10) mod 1000 = 936"
  "five_reverse_guarded_border_action 280 336 0 = Some ((316,410),1)"
  "five_reverse_guarded_border_action 280 936 0 = Some ((319,410),1)"
  by (simp_all add: five_reverse_guarded_border_action_def decimal_reverse_block3_def Let_def)

lemma five_one_zero_physical_controls:
  "five_reverse_step 2800503360 = 3165250410"
  "five_reverse_step 2800509360 = 3195250410"
  by (simp_all add: five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps)

ML \<open>
  val checked = @{thms five_one_zero_reblock five_one_zero_exposed_digit_controls
    five_one_zero_physical_controls};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted zero-strip reblocking";
\<close>

end
