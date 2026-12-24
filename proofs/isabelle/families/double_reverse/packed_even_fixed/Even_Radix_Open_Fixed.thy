theory Even_Radix_Open_Fixed
  imports Even_Radix_Open_Period.Even_Radix_Open_Period
begin

text \<open>These local laws describe the fixed action under explicit source and
seam assumptions. They do not establish refinement of the native issuer.\<close>

definition even_fixed_adjacent :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "even_fixed_adjacent m q previous digit \<longleftrightarrow>
    (let middle = m * (digit mod q) + previous div q in
      digit div m = middle mod q \<and> previous mod m = middle div q)"

lemma even_fixed_adjacent_triple:
  assumes "even_fixed_adjacent m q previous digit"
    "even_fixed_adjacent m q digit following"
  shows "even_open_triple m q previous digit following = digit"
proof -
  have upper: "(m * (digit mod q) + previous div q) mod q = digit div m"
    using assms(1) by (simp add: even_fixed_adjacent_def Let_def)
  have lower: "(m * (following mod q) + digit div q) div q = digit mod m"
    using assms(2) by (simp add: even_fixed_adjacent_def Let_def)
  show ?thesis
    unfolding even_open_triple_def
    by (simp only: upper lower; simp add: mult.commute)
qed

lemma even_fixed_period_output:
  assumes "even_fixed_adjacent m q
    (if n = 0 then units else even_period_source prefix cycle (n - 1))
    (even_period_source prefix cycle n)"
    "even_fixed_adjacent m q (even_period_source prefix cycle n)
      (even_period_source prefix cycle (n + 1))"
  shows "even_period_output m q units prefix cycle n = even_period_source prefix cycle n"
  unfolding even_period_output_def
  by (rule even_fixed_adjacent_triple[OF assms])

ML \<open>
  val checked = @{thms even_fixed_adjacent_triple even_fixed_period_output};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted fixed-period law";
\<close>

end
