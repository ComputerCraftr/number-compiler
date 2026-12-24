theory Even_Radix_Value_Bounds
  imports Even_Radix_Budget_Admission.Even_Radix_Budget_Admission
begin

text \<open>These radix-word bounds are arithmetic prerequisites for a
conservative bit budget. They do not assert Python iterator or native source
refinement and do not authorize a fallback or a repeated physical guard.\<close>

lemma even_word_digits_value_bound:
  assumes "0 < b" "list_all (\<lambda>digit. digit < b) digits"
  shows "even_word_value b digits < b ^ length digits"
  using assms
proof (induction digits)
  case Nil
  then show ?case by simp
next
  case (Cons digit tail)
  have digit: "digit < b" and valid: "list_all (\<lambda>digit. digit < b) tail"
    using Cons.prems by simp_all
  have bound: "even_word_value b tail < b ^ length tail"
    by (rule Cons.IH[OF Cons.prems(1) valid])
  have scale: "b * Suc (even_word_value b tail) \<le> b * b ^ length tail"
    by (rule mult_left_mono) (use bound in auto)
  show ?case using digit scale by (simp add: power_Suc; linarith)
qed

lemma even_high_trim_digits_valid:
  assumes "list_all P digits"
  shows "list_all P (even_high_trim digits)"
  using even_high_trim_decomposition[of digits] assms by (metis list_all_append)

lemma even_multiply_digits_valid:
  assumes m: "0 < m" and d: "0 < d"
      and valid: "list_all (\<lambda>digit. digit < m*d) digits"
  shows "list_all (\<lambda>digit. digit < m*d) (even_word_multiply (m*d) m 0 digits)"
proof -
  have bound:
    "list_all (\<lambda>digit. digit < m*d) (fst (even_forward_pass (m*d) m digits 0)) \<and>
      snd (even_forward_pass (m*d) m digits 0) < m"
    by (rule even_forward_pass_bounded[OF m d valid m])
  have width: "m \<le> m*d" using mult_left_mono[of 1 d m] d by simp
  show ?thesis using bound width even_forward_pass_multiply[of "m*d" m 0 digits]
    by (auto simp: list_all_append; linarith)
qed

lemma even_reflected_digits_valid:
  assumes "0 < m" "0 < d" "list_all (\<lambda>digit. digit < m*d) digits"
  shows "list_all (\<lambda>digit. digit < m*d) (even_word_reflected_step (m*d) m digits)"
proof -
  have valid: "list_all (\<lambda>digit. digit < m*d) (rev (even_high_trim digits))"
    using even_high_trim_digits_valid[OF assms(3)] by simp
  have mul: "list_all (\<lambda>digit. digit < m*d)
      (even_word_multiply (m*d) m 0 (rev (even_high_trim digits)))"
    by (rule even_multiply_digits_valid[OF assms(1,2) valid])
  show ?thesis using even_high_trim_digits_valid[OF mul]
    by (simp add: even_word_reflected_step_def)
qed

lemma even_reflected_iter_digits_valid:
  assumes "0 < m" "0 < d" "list_all (\<lambda>digit. digit < m*d) digits"
  shows "list_all (\<lambda>digit. digit < m*d)
    ((even_word_reflected_step (m*d) m ^^ n) digits)"
  using assms
  by (induction n) (simp_all add: even_reflected_digits_valid)

lemma even_reflected_iter_length_bound:
  "length ((even_word_reflected_step b m ^^ n) digits) \<le> length digits + n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?prev = "(even_word_reflected_step b m ^^ n) digits"
  have step: "length (even_word_reflected_step b m ?prev) \<le> Suc (length ?prev)"
    using even_reflected_word_length_upper[of b m ?prev]
      even_high_trim_length_upper[of ?prev] by linarith
  show ?case using step Suc.IH by simp
qed

lemma even_radix_word_physical_bit_bound:
  assumes m: "0 < m" and d: "0 < d" and radix: "1 \<le> m*d"
      and valid: "list_all (\<lambda>digit. digit < m*d) digits"
      and width: "length digits + n \<le> limit"
      and radix_power: "m*d \<le> 2^q" and bits: "q*limit \<le> bit_limit"
  shows "even_word_value (m*d) ((even_word_reflected_step (m*d) m ^^ n) digits) < 2^bit_limit"
proof -
  let ?word = "(even_word_reflected_step (m*d) m ^^ n) digits"
  have source: "list_all (\<lambda>digit. digit < m*d) ?word"
    by (rule even_reflected_iter_digits_valid[OF m d valid])
  have length: "length ?word \<le> limit"
    using even_reflected_iter_length_bound[where b="m*d" and m=m and n=n and digits=digits] width by linarith
  have word_bound: "even_word_value (m*d) ?word < (m*d) ^ length ?word"
    by (rule even_word_digits_value_bound[OF _ source]) (use m d in simp)
  have first: "(m*d) ^ length ?word \<le> (m*d)^limit"
    by (rule power_increasing[OF length radix])
  have second: "(m*d)^limit \<le> (2^q)^limit"
    by (rule power_mono[OF radix_power]) simp
  have third: "(2::nat)^(q*limit) \<le> 2^bit_limit"
    by (rule power_increasing[OF bits]) simp
  show ?thesis using word_bound first second third by (simp only: power_mult; linarith)
qed

text \<open>The runtime's division-derived limit is sufficient when the
actual source digit length and bit-length bound are established separately.
A native source token, finite H endpoint, Python first-refusal and exact
fallback still need their own refinement.\<close>

lemma even_budget_division_bound:
  fixes bit_limit q :: nat
  shows "q * (bit_limit div q) \<le> bit_limit"
  using div_mult_mod_eq[of bit_limit q] by (metis le_add1 mult.commute)

ML \<open>
 val checked = @{thms even_word_digits_value_bound even_high_trim_digits_valid
   even_multiply_digits_valid even_reflected_digits_valid even_reflected_iter_digits_valid
   even_reflected_iter_length_bound even_radix_word_physical_bit_bound even_budget_division_bound};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
