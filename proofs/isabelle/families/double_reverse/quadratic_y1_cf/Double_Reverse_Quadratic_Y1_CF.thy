theory Double_Reverse_Quadratic_Y1_CF
  imports Double_Reverse_Quadratic_Y1_Irrational.Double_Reverse_Quadratic_Y1_Irrational
begin

text \<open>The ordinary continued-fraction complete quotient starts at the
actual padded output. A positive fractional remainder permits the usual
reciprocal step. No statement about eventual periodicity is made here.\<close>
primrec y1_cf_complete :: "nat \<Rightarrow> real" where
  "y1_cf_complete 0 = quadratic_seed_output 1 0 2"
| "y1_cf_complete (Suc n) = inverse (frac (y1_cf_complete n))"

definition y1_cf_coefficient :: "nat \<Rightarrow> int" where
  "y1_cf_coefficient n = floor (y1_cf_complete n)"

lemma y1_cf_complete_irrational: "y1_cf_complete n \<notin> \<rat>"
proof (induction n)
  case 0 show ?case using y1_padded_output_irrational by simp
next
  case (Suc n) then show ?case by simp
qed

lemma y1_cf_remainder_positive: "0 < frac (y1_cf_complete n)"
proof -
  have irrational: "frac (y1_cf_complete n) \<notin> \<rat>"
    using y1_cf_complete_irrational[of n] by simp
  have nonzero: "frac (y1_cf_complete n) \<noteq> 0" using irrational by (metis Rats_0)
  have "0 \<le> frac (y1_cf_complete n)" by simp
  then show ?thesis using nonzero by linarith
qed

theorem y1_cf_never_terminates:
  "frac (y1_cf_complete n) \<noteq> 0"
  using y1_cf_remainder_positive[of n] by simp

lemma y1_cf_coefficient_bounds:
  "of_int (y1_cf_coefficient n) < y1_cf_complete n"
  "y1_cf_complete n < of_int (y1_cf_coefficient n) + 1"
proof -
  have split: "frac (y1_cf_complete n) =
      y1_cf_complete n - of_int (floor (y1_cf_complete n))"
    by (simp only: frac_def)
  show "of_int (y1_cf_coefficient n) < y1_cf_complete n"
    using y1_cf_remainder_positive[of n] split unfolding y1_cf_coefficient_def by linarith
  show "y1_cf_complete n < of_int (y1_cf_coefficient n) + 1"
    using frac_lt_1[of "y1_cf_complete n"] split unfolding y1_cf_coefficient_def by linarith
qed

lemma y1_cf_step:
  "y1_cf_complete n = of_int (y1_cf_coefficient n) + inverse (y1_cf_complete (Suc n))"
  unfolding y1_cf_coefficient_def by (simp add: frac_def)

ML \<open>
  val checked = @{thms y1_cf_complete_irrational y1_cf_remainder_positive
    y1_cf_never_terminates y1_cf_coefficient_bounds y1_cf_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 continued-fraction source";
\<close>
end
