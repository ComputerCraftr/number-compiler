theory Rule90_Entry
  imports Pascal_Lucas_Arithmetic
begin

text \<open>The following finite entry argument uses an explicit one-digit
  reversal contract.  It is not yet a refinement of the Python owner and
  says nothing about the orbit after the entry tick.\<close>

definition rule90_entry_q :: "nat \<Rightarrow> nat" where
  "rule90_entry_q m = (\<Sum>j<m. 4^j)"

definition rule90_entry_base :: "nat \<Rightarrow> nat" where
  "rule90_entry_base m = 2 * rule90_entry_q m"

lemma rule90_entry_q_geometric:
  "rule90_entry_q m = (4^m - 1) div 3"
  unfolding rule90_entry_q_def by (rule rule90_four_sum)

lemma rule90_entry_q_identity:
  "3 * rule90_entry_q m + 1 = 4^m"
proof -
  show ?thesis unfolding rule90_entry_q_def by (rule rule90_four_geometric)
qed

lemma rule90_entry_base_geometric:
  "rule90_entry_base m = 2 * ((4^m - 1) div 3)"
  by (simp add: rule90_entry_base_def rule90_entry_q_geometric)

lemma rule90_entry_q_at_least_two:
  assumes "m \<ge> 2"
  shows "rule90_entry_q m \<ge> 2"
proof -
  have "(4::nat)^2 \<le> 4^m" by (rule power_increasing[OF assms]) simp
  with rule90_entry_q_identity[of m] show ?thesis by simp
qed

lemma rule90_entry_power_is_one_digit:
  assumes m: "m \<ge> 2" and i: "i < 2*m"
  shows "2^i < rule90_entry_base m"
proof -
  have exponent: "i + 1 \<le> 2*m" using i by linarith
  have power: "(2::nat)^(i+1) \<le> 2^(2*m)"
    by (rule power_increasing[OF exponent]) simp
  have square: "(2::nat)^(2*m) = 4^m" by (simp add: power_mult)
  have twice: "2 * 2^i \<le> 3 * rule90_entry_q m + 1"
  proof -
    have "2 * 2^i = (2::nat)^(i+1)" by (simp add: power_Suc mult.commute)
    also have "... \<le> 2^(2*m)" by (rule power)
    also have "... = 4^m" by (rule square)
    also have "... = 3 * rule90_entry_q m + 1"
      by (rule rule90_entry_q_identity[symmetric])
    finally show ?thesis .
  qed
  with rule90_entry_q_at_least_two[OF m] show ?thesis
    unfolding rule90_entry_base_def by linarith
qed

lemma rule90_seed_one_entry_under_one_digit_contract:
  fixes physical_step :: "nat \<Rightarrow> nat"
  assumes m: "m \<ge> 2"
    and one_digit: "\<And>x. x < rule90_entry_base m \<Longrightarrow> physical_step x = 2*x"
    and tick: "i \<le> 2*m"
  shows "(physical_step ^^ i) 1 = 2^i"
  using tick
proof (induction i)
  case 0
  then show ?case by simp
next
  case (Suc i)
  have before: "i < 2*m" using Suc.prems by linarith
  have bound: "2^i < rule90_entry_base m"
    by (rule rule90_entry_power_is_one_digit[OF m before])
  have prior: "(physical_step ^^ i) 1 = 2^i"
    by (rule Suc.IH) (use before in linarith)
  show ?case using prior one_digit[OF bound]
    by (simp add: power_Suc)
qed

lemma rule90_seed_one_entry_tick:
  fixes physical_step :: "nat \<Rightarrow> nat"
  assumes m: "m \<ge> 2"
    and one_digit: "\<And>x. x < rule90_entry_base m \<Longrightarrow> physical_step x = 2*x"
  shows "(physical_step ^^ (2*m)) 1 =
    rule90_entry_base m + rule90_entry_q m + 1"
proof -
  have "(physical_step ^^ (2*m)) 1 = 2^(2*m)"
    by (rule rule90_seed_one_entry_under_one_digit_contract[OF m one_digit order_refl])
  also have "... = 4^m" by (simp add: power_mult)
  also have "... = rule90_entry_base m + rule90_entry_q m + 1"
    using rule90_entry_q_identity[of m] by (simp add: rule90_entry_base_def algebra_simps)
  finally show ?thesis .
qed

ML \<open>
 val checked = @{thms
   rule90_entry_q_geometric
   rule90_entry_q_identity
   rule90_entry_base_geometric
   rule90_entry_q_at_least_two
   rule90_entry_power_is_one_digit
   rule90_seed_one_entry_under_one_digit_contract
   rule90_seed_one_entry_tick};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
