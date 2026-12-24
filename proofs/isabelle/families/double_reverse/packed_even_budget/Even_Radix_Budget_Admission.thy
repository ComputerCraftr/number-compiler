theory Even_Radix_Budget_Admission
  imports Even_Radix_Source_Contract.Even_Radix_Source_Contract
    Prefix_Effect_Core.Prefix_Effect
begin

text \<open>Finite word-width bounds for a conservative physical budget.
These statements do not certify the Python iterator, native implementation,
source contract or a repeating guard.\<close>

lemma even_multiply_word_length_upper:
  "length (even_word_multiply b m carry digits) \<le> Suc (length digits)"
  by (induction digits arbitrary: carry) (auto split: if_splits)

lemma even_high_trim_length_upper:
  "length (even_high_trim digits) \<le> length digits"
  using even_high_trim_width[of digits] by linarith

lemma even_reflected_word_length_upper:
  "length (even_word_reflected_step b m digits) \<le>
    Suc (length (even_high_trim digits))"
proof -
  have mul: "length (even_word_multiply b m 0 (rev (even_high_trim digits))) \<le>
      Suc (length (even_high_trim digits))"
    using even_multiply_word_length_upper[of b m 0 "rev (even_high_trim digits)"] by simp
  have trim: "length (even_word_reflected_step b m digits) \<le>
      length (even_word_multiply b m 0 (rev (even_high_trim digits)))"
    using even_high_trim_length_upper[of "even_word_multiply b m 0 (rev (even_high_trim digits))"]
    by (simp add: even_word_reflected_step_def)
  show ?thesis using mul trim by linarith
qed

lemma even_reflected_owner_width_upper:
  "even_owner_word_width (even_word_reflected_step b m digits) \<le>
    Suc (even_owner_word_width digits)"
proof -
  have bound: "length (even_word_reflected_step b m digits) \<le>
      Suc (length (even_high_trim digits))"
    by (rule even_reflected_word_length_upper)
  have trimmed:
    "even_high_trim (even_word_reflected_step b m digits) =
      even_word_reflected_step b m digits"
    by (simp add: even_word_reflected_step_def even_high_trim_idempotent)
  show ?thesis using bound trimmed
    by (auto simp: even_owner_word_width_def split: if_splits; linarith)
qed

lemma even_reflected_owner_iter_width:
  "even_owner_word_width ((even_word_reflected_step b m ^^ n) digits) \<le>
    even_owner_word_width digits + n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have one: "even_owner_word_width
      (even_word_reflected_step b m ((even_word_reflected_step b m ^^ n) digits)) \<le>
      Suc (even_owner_word_width ((even_word_reflected_step b m ^^ n) digits))"
    by (rule even_reflected_owner_width_upper)
  show ?case using one Suc.IH by simp
qed

lemma even_width_prefix_budget:
  assumes "even_owner_word_width digits + n \<le> limit" and "k \<le> n"
  shows "even_owner_word_width ((even_word_reflected_step b m ^^ k) digits) \<le> limit"
  using even_reflected_owner_iter_width[where n=k and b=b and m=m and digits=digits] assms by linarith

lemma even_width_prefix_effect_guard:
  assumes "n \<le> balance"
  shows "prefix_guard (\<lambda>_::unit. -1) (int balance) (replicate n ())"
proof -
  have total: "sum_list (replicate k (-1::int)) = -int k" for k
    by (induction k) auto
  show ?thesis using assms unfolding prefix_guard_def by (auto simp: total)
qed

text \<open>The last lemma uses an exact minus-one abstract expenditure and
is conservative for a physical width that can also remain unchanged or
shrink. A source issuer still must prove valid digit bounds, b-power versus
bit cap, first-refusal behavior and alignment of native normalized charts.\<close>

ML \<open>
 val checked = @{thms even_multiply_word_length_upper even_high_trim_length_upper
   even_reflected_word_length_upper even_reflected_owner_width_upper
   even_reflected_owner_iter_width even_width_prefix_budget even_width_prefix_effect_guard};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
