theory Double_Reverse_Quadratic_Y1_CF_Continuant
  imports Double_Reverse_Quadratic_Y1_CF_Contraction.Double_Reverse_Quadratic_Y1_CF_Contraction
    Shared_Carry_Dynamics.Ordered_Matrix_Program_Algebra
begin

text \<open>The matrix contains actual ordinary-CF coefficients, not a finite
observation or a separately supplied period. Its product order is the inverse
of chronological quotient iteration.\<close>
fun y1_cf_continuant :: "nat \<Rightarrow> nat \<Rightarrow> int ordered_matrix2" where
  "y1_cf_continuant n 0 = ordered_matrix2_identity"
| "y1_cf_continuant n (Suc p) = ordered_matrix2_multiply
    (Ordered_Matrix2 (y1_cf_coefficient n) 1 1 0) (y1_cf_continuant (Suc n) p)"

lemma y1_cf_continuant_nonnegative:
  assumes "1 \<le> n"
  shows "case y1_cf_continuant n p of Ordered_Matrix2 A B C D \<Rightarrow>
    1 \<le> A \<and> 0 \<le> B \<and> 0 \<le> C \<and> 0 \<le> D"
  using assms
proof (induction p arbitrary: n)
  case 0 then show ?case by (simp add: ordered_matrix2_identity_def)
next
  case (Suc p)
  obtain A B C D where matrix: "y1_cf_continuant (Suc n) p = Ordered_Matrix2 A B C D"
    by (cases "y1_cf_continuant (Suc n) p") auto
  have tail: "1 \<le> A" "0 \<le> B" "0 \<le> C" "0 \<le> D"
    using Suc.IH[of "Suc n"] by (simp_all add: matrix)
  obtain j where n: "n = Suc j" using Suc.prems by (cases n) auto
  have a: "1 \<le> y1_cf_coefficient n" unfolding n by (rule y1_cf_positive_coefficient)
  have prod: "1 \<le> y1_cf_coefficient n*A"
  proof -
    have "(1::int)*1 \<le> y1_cf_coefficient n*A"
      by (rule mult_mono[OF a tail(1)]) (use a in auto)
    then show ?thesis by simp
  qed
  have prod_b: "0 \<le> y1_cf_coefficient n*B"
    by (rule mult_nonneg_nonneg) (use a tail(2) in auto)
  show ?case using tail prod prod_b by (simp add: matrix; linarith)
qed

lemma y1_cf_continuant_lower_left:
  assumes "1 \<le> n" "0 < p"
    and matrix: "y1_cf_continuant n p = Ordered_Matrix2 A B C D"
  shows "1 \<le> C"
proof -
  obtain k where p: "p = Suc k" using assms(2) by (cases p) auto
  obtain E F G H where tail: "y1_cf_continuant (Suc n) k = Ordered_Matrix2 E F G H"
    by (cases "y1_cf_continuant (Suc n) k") auto
  have "1 \<le> E" using y1_cf_continuant_nonnegative[of "Suc n" k] by (simp add: tail)
  then show ?thesis using matrix by (simp add: p tail)
qed

lemma y1_cf_step_homogeneous:
  "y1_cf_complete n * y1_cf_complete (Suc n) =
    of_int (y1_cf_coefficient n) * y1_cf_complete (Suc n) + 1"
proof -
  have nz: "y1_cf_complete (Suc n) \<noteq> 0"
    using y1_cf_complete_after_first[of n] by linarith
  have eq: "y1_cf_complete n * y1_cf_complete (Suc n) =
      (of_int (y1_cf_coefficient n) + inverse (y1_cf_complete (Suc n))) *
        y1_cf_complete (Suc n)"
    by (rule arg_cong[OF y1_cf_step[of n], where f="\<lambda>x. x * y1_cf_complete (Suc n)"])
  have inv: "inverse (y1_cf_complete (Suc n)) * y1_cf_complete (Suc n) = 1"
    by (rule left_inverse[OF nz])
  show ?thesis
    by (rule trans[OF eq], subst distrib_right, subst inv, rule refl)
qed

lemma y1_cf_continuant_transport:
  "case y1_cf_continuant n p of Ordered_Matrix2 A B C D \<Rightarrow>
    of_int A * y1_cf_complete (n+p) + of_int B =
      y1_cf_complete n * (of_int C * y1_cf_complete (n+p) + of_int D)"
proof (induction p arbitrary: n)
  case 0 then show ?case by (simp add: ordered_matrix2_identity_def)
next
  case (Suc p)
  obtain A B C D where matrix: "y1_cf_continuant (Suc n) p = Ordered_Matrix2 A B C D"
    by (cases "y1_cf_continuant (Suc n) p") auto
  let ?z = "y1_cf_complete (n+Suc p)"
  let ?w = "of_int C * ?z + of_int D :: real"
  have tail: "of_int A * ?z + of_int B = y1_cf_complete (Suc n) * ?w"
    using Suc.IH[of "Suc n"] by (simp add: matrix add_Suc_right)
  have transform: "y1_cf_complete n * (of_int A * ?z + of_int B) =
      of_int (y1_cf_coefficient n) * (of_int A * ?z + of_int B) + ?w"
    unfolding tail
    by (simp only: mult.assoc[symmetric] y1_cf_step_homogeneous distrib_right mult_1_left)
  show ?case using transform by (simp add: matrix algebra_simps)
qed

theorem y1_cf_repeated_quotient_quadratic:
  assumes start: "1 \<le> n" and positive: "0 < p"
    and repeated: "y1_cf_complete (n+p) = y1_cf_complete n"
  shows "\<exists>A B C :: int. A \<noteq> 0 \<and>
    of_int A * (y1_cf_complete n)^2 + of_int B * y1_cf_complete n + of_int C = 0"
proof -
  obtain A B C D where matrix: "y1_cf_continuant n p = Ordered_Matrix2 A B C D"
    by (cases "y1_cf_continuant n p") auto
  have lower: "1 \<le> C" by (rule y1_cf_continuant_lower_left[OF start positive matrix])
  let ?x = "y1_cf_complete n"
  have fixed: "of_int A * ?x + of_int B = ?x * (of_int C * ?x + of_int D)"
    using y1_cf_continuant_transport[of n p] by (simp add: matrix repeated)
  have poly: "of_int C * ?x^2 + of_int (D-A) * ?x + of_int (-B) = 0"
  proof -
    have eq: "of_int C * ?x^2 + of_int (D-A) * ?x + of_int (-B) =
        ?x * (of_int C * ?x + of_int D) - (of_int A * ?x + of_int B)"
      by (simp add: power2_eq_square algebra_simps)
    show ?thesis using fixed eq by simp
  qed
  have nonzero: "C \<noteq> 0" using lower by linarith
  show ?thesis by (rule exI[of _ C], rule exI[of _ "D-A"], rule exI[of _ "-B"],
    rule conjI[OF nonzero poly])
qed

ML \<open>
  val checked = @{thms y1_cf_continuant_nonnegative y1_cf_continuant_lower_left
    y1_cf_step_homogeneous y1_cf_continuant_transport y1_cf_repeated_quotient_quadratic};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 continuant relation";
\<close>
end
