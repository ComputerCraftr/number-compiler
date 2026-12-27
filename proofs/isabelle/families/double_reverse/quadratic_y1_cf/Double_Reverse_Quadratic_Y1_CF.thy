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

text \<open>A certified interval in one integer cell determines the actual
coefficient. A strictly positive lower remainder permits the next interval
to be transported through the reciprocal in reverse order. These are
finite source-linked guards, not a claim that a digit stream repeats.\<close>

lemma y1_cf_guarded_interval_step:
  fixes lo hi :: real and a :: int
  assumes lower: "of_int a < lo" and upper: "hi < of_int a + 1"
    and source: "lo \<le> y1_cf_complete n" "y1_cf_complete n \<le> hi"
  shows "y1_cf_coefficient n = a"
    "0 < lo-of_int a" "0 < hi-of_int a"
    "inverse (hi-of_int a) \<le> y1_cf_complete (Suc n)"
    "y1_cf_complete (Suc n) \<le> inverse (lo-of_int a)"
proof -
  let ?x = "y1_cf_complete n"
  have xlow: "of_int a \<le> ?x" using lower source(1) by linarith
  have xhigh: "?x < of_int a + 1" using upper source(2) by linarith
  have digit: "y1_cf_coefficient n = a"
    unfolding y1_cf_coefficient_def by (rule floor_unique[OF xlow xhigh])
  have low_pos: "0 < lo-of_int a" using lower by linarith
  have x_pos: "0 < ?x-of_int a" using lower source(1) by linarith
  have high_pos: "0 < hi-of_int a" using x_pos source(2) by linarith
  have lo_x: "lo-of_int a \<le> ?x-of_int a" using source(1) by simp
  have x_hi: "?x-of_int a \<le> hi-of_int a" using source(2) by simp
  have floor_eq: "floor ?x = a" using digit unfolding y1_cf_coefficient_def .
  have next_value: "y1_cf_complete (Suc n) = inverse (?x-of_int a)"
    by (simp only: y1_cf_complete.simps frac_def floor_eq)
  have lower_inv: "inverse (hi-of_int a) \<le> inverse (?x-of_int a)"
    by (rule le_imp_inverse_le[OF x_hi x_pos])
  have upper_inv: "inverse (?x-of_int a) \<le> inverse (lo-of_int a)"
    by (rule le_imp_inverse_le[OF lo_x low_pos])
  show "y1_cf_coefficient n = a" by (rule digit)
  show "0 < lo-of_int a" by (rule low_pos)
  show "0 < hi-of_int a" by (rule high_pos)
  show "inverse (hi-of_int a) \<le> y1_cf_complete (Suc n)" using lower_inv next_value by simp
  show "y1_cf_complete (Suc n) \<le> inverse (lo-of_int a)" using upper_inv next_value by simp
qed

corollary y1_cf_guarded_next_coefficient:
  fixes lo hi :: real and a k :: int
  assumes lower: "of_int a < lo" and upper: "hi < of_int a + 1"
    and source: "lo \<le> y1_cf_complete n" "y1_cf_complete n \<le> hi"
    and cell: "of_int k \<le> inverse (hi-of_int a)"
      "inverse (lo-of_int a) < of_int k+1"
  shows "y1_cf_coefficient (Suc n) = k"
proof -
  note step = y1_cf_guarded_interval_step[OF lower upper source]
  have low: "of_int k \<le> y1_cf_complete (Suc n)" using cell(1) step(4) by linarith
  have high: "y1_cf_complete (Suc n) < of_int k+1" using cell(2) step(5) by linarith
  show ?thesis unfolding y1_cf_coefficient_def by (rule floor_unique[OF low high])
qed

ML \<open>
  val checked = @{thms y1_cf_complete_irrational y1_cf_remainder_positive
    y1_cf_never_terminates y1_cf_coefficient_bounds y1_cf_step
    y1_cf_guarded_interval_step y1_cf_guarded_next_coefficient};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 continued-fraction source";
\<close>
end
