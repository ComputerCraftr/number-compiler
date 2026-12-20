theory Five_Reverse_Uniform_Band
  imports Five_Reverse.Five_Reverse_Packed_Consumer
    Shared_Carry_Dynamics.Decimal_Word_Reversal
    Shared_Carry_Dynamics.Reflected_Padded_Physical_Trim
begin

text \<open>
A run of equal nonzero digits loses only its first digit to the incoming
fringe. The remaining run has one receiving digit. In units-first
orientation, high-zero normalization stops before that nonzero run.
\<close>

fun five_band_word :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "five_band_word [] c = (if c=0 then [] else [c])"
| "five_band_word (d#ds) c =
    ((5*d+c) mod 10) # five_band_word ds ((5*d+c) div 10)"

lemma five_band_word_value:
  "decimal_lsd_value (five_band_word w c) = 5*decimal_lsd_value w+c"
proof (induction w arbitrary: c)
  case Nil
  then show ?case by (simp add: decimal_lsd_value.simps)
next
  case (Cons d w)
  have split: "10*((5*d+c) div 10) + (5*d+c) mod 10 = 5*d+c"
    using div_mult_mod_eq[of "5*d+c" 10] by (simp add: mult.commute)
  have "decimal_lsd_value (five_band_word (d#w) c) =
      10*(5*decimal_lsd_value w) + (10*((5*d+c) div 10) + (5*d+c) mod 10)"
    using Cons.IH[of "(5*d+c) div 10"] by (simp add: decimal_lsd_value.simps algebra_simps)
  also have "... = 5*decimal_lsd_value (d#w)+c"
    by (simp only: split decimal_lsd_value.simps) (simp add: algebra_simps)
  finally show ?case .
qed

lemma five_band_stable_inlet:
  assumes "d < 10"
  shows "five_band_word (replicate n d @ tail) (d div 2) =
    replicate n ((5*d+d div 2) mod 10) @ five_band_word tail (d div 2)"
proof -
  have "d div 2 < 5" by (rule five_digit_carry_bound[OF assms])
  note carry = five_bcd_lane_carries(1)[OF assms this]
  show ?thesis by (induction n) (simp_all add: carry)
qed

lemma five_band_exact_successor:
  assumes "d < 10" "c < 5"
  shows "five_band_word (replicate (Suc n) d @ tail) c =
    ((5*d+c) mod 10 # replicate n ((5*d+d div 2) mod 10)) @
      five_band_word tail (d div 2)"
  using five_bcd_lane_carries(1)[OF assms] five_band_stable_inlet[OF assms(1), of n tail]
  by simp

lemma five_band_receiving_digit:
  fixes d :: nat
  assumes "0 < d" "d < 10"
  shows "0 < (5*d+d div 2) mod 10" "(5*d+d div 2) mod 10 < 10"
proof -
  have cases: "d=1 \<or> d=2 \<or> d=3 \<or> d=4 \<or> d=5 \<or> d=6 \<or> d=7 \<or> d=8 \<or> d=9"
    using assms by arith
  show "0 < (5*d+d div 2) mod 10" using cases by (elim disjE) simp_all
  show "(5*d+d div 2) mod 10 < 10" by simp
qed

lemma five_band_trim_at_fringe:
  assumes "d \<noteq> 0"
  shows "reflected_trim_high (prefix @ replicate (Suc n) d @ suffix) =
    prefix @ replicate (Suc n) d @ reflected_trim_high suffix"
  using assms by (simp add: reflected_trim_high_def dropWhile_append)

theorem five_band_physical_value:
  assumes dec: "list_all (\<lambda>d. d < 10) w"
    and nonempty: "w \<noteq> []" and high: "last w > 0"
  shows "decimal_lsd_value (reflected_trim_high (five_band_word (rev w) 0)) =
    five_reverse_step (decimal_lsd_value w)"
  using decimal_reverse_lsd_value[OF dec nonempty high]
  by (simp add: reflected_trim_high_value five_band_word_value five_reverse_step_def)

ML \<open>
  val checked = @{thms five_band_word_value five_band_exact_successor
    five_band_receiving_digit five_band_trim_at_fringe five_band_physical_value};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Five reversal uniform band used an untrusted proof";
\<close>

end
