theory XOR_Reverse_Octal_Fixed_Chart
  imports Main
begin

text \<open>The finite physical-cell checker issues a fixed chart only after all
eight source-bound rows have their exact successor, with the last returning
to phase two. The result is independent of the magnitude of the query.\<close>

definition xor_chart_phase :: "nat \<Rightarrow> nat" where
  "xor_chart_phase n = (if n < 2 then n else 2 + (n-2) mod 6)"

lemma xor_chart_phase_bound:
  "xor_chart_phase n < 8"
  by (simp add: xor_chart_phase_def)

lemma xor_chart_phase_next:
  "xor_chart_phase (Suc (xor_chart_phase n)) = xor_chart_phase (Suc n)"
proof (cases "n < 2")
  case True
  then have "n = 0 \<or> n = 1" by arith
  then show ?thesis by (auto simp: xor_chart_phase_def)
next
  case False
  then obtain k where n: "n = 2+k" by (metis le_add_diff_inverse not_less)
  have displaced: "Suc (k mod 6) mod 6 = Suc k mod 6"
    by (simp only: Suc_eq_plus1 mod_add_left_eq)
  show ?thesis
    unfolding n xor_chart_phase_def
    by (simp add: displaced)
qed

theorem xor_chart_physical_successor:
  fixes row :: "nat \<Rightarrow> 'a"
  assumes source: "row 0 = seed"
    and transitions: "\<And>phase. phase < 8 \<Longrightarrow>
      step (row phase) = row (xor_chart_phase (Suc phase))"
  shows "(step ^^ n) seed = row (xor_chart_phase n)"
proof (induction n)
  case 0
  then show ?case using source by (simp add: xor_chart_phase_def)
next
  case (Suc n)
  have valid: "xor_chart_phase n < 8" by (rule xor_chart_phase_bound)
  show ?case
    using transitions[OF valid] Suc.IH
    by (simp only: funpow.simps comp_apply Suc.IH xor_chart_phase_next)
qed

ML \<open>
  val checked = @{thms xor_chart_phase_bound xor_chart_phase_next
    xor_chart_physical_successor};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Fixed xor chart proof is unchecked";
\<close>

end
