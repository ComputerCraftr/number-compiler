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

lemma y1_cf_fixed_matrix_relation:
  assumes matrix: "y1_cf_continuant n p = Ordered_Matrix2 A B C D"
    and repeated: "y1_cf_complete (n+p) = y1_cf_complete n"
  shows "of_int C * (y1_cf_complete n)^2 + of_int (D-A) * y1_cf_complete n + of_int (-B) = 0"
proof -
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
  show ?thesis by (rule poly)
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
  note poly = y1_cf_fixed_matrix_relation[OF matrix repeated]
  have nonzero: "C \<noteq> 0" using lower by linarith
  show ?thesis by (rule exI[of _ C], rule exI[of _ "D-A"], rule exI[of _ "-B"],
    rule conjI[OF nonzero poly])
qed

text \<open>Clear the nonzero fractional remainder one step at a time. The
leading coefficient may vanish, so nonzeroness is retained jointly.\<close>
lemma y1_cf_backward_coefficients_nonzero:
  fixes A B C a :: int
  assumes "A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0"
  shows "C \<noteq> 0 \<or> B-2*a*C \<noteq> 0 \<or> A-a*B+a^2*C \<noteq> 0"
  using assms by (cases "C=0"; cases "B=0"; simp_all)

lemma y1_cf_quadratic_backstep:
  fixes A B C :: int
  assumes rel: "of_int A * (y1_cf_complete (Suc n))^2 +
    of_int B * y1_cf_complete (Suc n) + of_int C = 0"
  shows "of_int C * (y1_cf_complete n)^2 +
    of_int (B-2*y1_cf_coefficient n*C) * y1_cf_complete n +
    of_int (A-y1_cf_coefficient n*B+(y1_cf_coefficient n)^2*C) = 0"
proof -
  let ?x = "y1_cf_complete n"
  let ?a = "of_int (y1_cf_coefficient n) :: real"
  let ?t = "frac ?x"
  have nz: "?t \<noteq> 0" by (rule y1_cf_never_terminates)
  have split: "?x = ?a+?t" by (simp add: y1_cf_coefficient_def frac_def)
  have inv: "inverse ?t * ?t = 1" using nz by simp
  have inv_square: "(inverse ?t)^2 * ?t^2 = 1"
    by (simp only: power_mult_distrib[symmetric] inv power_one)
  have inv_linear: "inverse ?t * ?t^2 = ?t"
    by (simp only: power2_eq_square mult.assoc[symmetric] inv mult_1_left)
  have clear: "(of_int A * (inverse ?t)^2 + of_int B * inverse ?t + of_int C)*?t^2 =
      of_int A + of_int B*?t + of_int C*?t^2"
    by (simp only: distrib_right mult.assoc inv_square inv_linear mult_1_right)
  have zero: "of_int A + of_int B*?t + of_int C*?t^2 = 0"
    using rel unfolding y1_cf_complete.simps clear[symmetric] by simp
  have rearrange: "of_int C * (?a+?t)^2 +
      of_int (B-2*y1_cf_coefficient n*C) * (?a+?t) +
      of_int (A-y1_cf_coefficient n*B+(y1_cf_coefficient n)^2*C) =
      of_int A + of_int B*?t + of_int C*?t^2"
    by (simp add: power2_eq_square algebra_simps)
  have polynomial: "of_int C * ?x^2 +
      of_int (B-2*y1_cf_coefficient n*C) * ?x +
      of_int (A-y1_cf_coefficient n*B+(y1_cf_coefficient n)^2*C) =
      of_int A + of_int B*?t + of_int C*?t^2"
    by (rule trans[OF _ rearrange], rule arg_cong[OF split])
  show ?thesis using polynomial zero by simp
qed

lemma y1_cf_quadratic_back_to_output:
  fixes A B C :: int
  assumes nonzero: "A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0"
    and rel: "of_int A * (y1_cf_complete n)^2 + of_int B * y1_cf_complete n + of_int C = 0"
  shows "\<exists>A B C :: int. (A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0) \<and>
    of_int A * (quadratic_seed_output 1 0 2)^2 +
      of_int B * quadratic_seed_output 1 0 2 + of_int C = 0"
  using nonzero rel
proof (induction n arbitrary: A B C)
  case 0
  then show ?case by (intro exI[of _ A] exI[of _ B] exI[of _ C]) simp
next
  case (Suc n)
  have nz: "C \<noteq> 0 \<or> B-2*y1_cf_coefficient n*C \<noteq> 0 \<or>
      A-y1_cf_coefficient n*B+(y1_cf_coefficient n)^2*C \<noteq> 0"
    by (rule y1_cf_backward_coefficients_nonzero[OF Suc.prems(1)])
  have eq: "of_int C * (y1_cf_complete n)^2 +
      of_int (B-2*y1_cf_coefficient n*C) * y1_cf_complete n +
      of_int (A-y1_cf_coefficient n*B+(y1_cf_coefficient n)^2*C) = 0"
    by (rule y1_cf_quadratic_backstep[OF Suc.prems(2)])
  show ?case by (rule Suc.IH[OF nz eq])
qed

theorem y1_cf_periodic_coefficients_imply_quadratic:
  assumes positive: "0 < p"
    and periodic: "\<And>j. n \<le> j \<Longrightarrow> y1_cf_coefficient (j+p) = y1_cf_coefficient j"
  shows "\<exists>A B C :: int. (A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0) \<and>
    of_int A * (quadratic_seed_output 1 0 2)^2 +
      of_int B * quadratic_seed_output 1 0 2 + of_int C = 0"
proof -
  have repeated: "y1_cf_complete (Suc n+p) = y1_cf_complete (Suc n)"
    by (rule y1_cf_periodic_coefficients_repeat_quotient) (use periodic in auto)
  have start: "1 \<le> Suc n" by simp
  obtain A B C :: int where nz: "A \<noteq> 0" and rel:
      "of_int A * (y1_cf_complete (Suc n))^2 + of_int B * y1_cf_complete (Suc n) + of_int C = 0"
    using y1_cf_repeated_quotient_quadratic[OF start positive repeated] by blast
  have joint: "A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0" using nz by simp
  show ?thesis by (rule y1_cf_quadratic_back_to_output[OF joint rel])
qed

text \<open>Because this is the actual irrational Y1 output, an eventual
ordinary-CF period would yield a genuine quadratic, with positive nonsquare
discriminant. This necessary condition does not establish nonperiodicity.\<close>

lemma y1_integer_linear_nonzero:
  fixes B C :: int
  assumes "B \<noteq> 0"
  shows "of_int B * quadratic_seed_output 1 0 2 + of_int C \<noteq> (0::real)"
proof
  assume eq: "of_int B * quadratic_seed_output 1 0 2 + of_int C = (0::real)"
  have nonzero: "(of_int B :: real) \<noteq> 0" using assms by simp
  have prod: "of_int B * quadratic_seed_output 1 0 2 = -(of_int C :: real)"
    using eq by linarith
  have product: "quadratic_seed_output 1 0 2 * of_int B = -(of_int C :: real)"
    using prod by (simp only: mult.commute)
  have quotient_eq: "quadratic_seed_output 1 0 2 = -(of_int C :: real) / of_int B"
    by (rule iffD2[OF nonzero_eq_divide_eq[OF nonzero]], rule product)
  have "quadratic_seed_output 1 0 2 \<in> \<rat>" unfolding quotient_eq by simp
  then show False using y1_padded_output_irrational by contradiction
qed

lemma y1_quadratic_relation_discriminant:
  fixes A B C :: int
  assumes nonzero: "A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0"
    and relation: "of_int A * (quadratic_seed_output 1 0 2)^2 +
      of_int B * quadratic_seed_output 1 0 2 + of_int C = (0::real)"
  shows "A \<noteq> 0" "0 < B^2-4*A*C" "\<And>d::int. B^2-4*A*C \<noteq> d^2"
proof -
  let ?y = "quadratic_seed_output 1 0 2"
  have leading: "A \<noteq> 0"
  proof
    assume zero: "A = 0"
    have "B \<noteq> 0" using nonzero relation zero by auto
    moreover have "of_int B * ?y + of_int C = (0::real)" using relation zero by simp
    ultimately show False using y1_integer_linear_nonzero by blast
  qed
  have twice: "2*A \<noteq> 0" using leading by simp
  have linear: "2 * of_int A * ?y + of_int B \<noteq> (0::real)"
    using y1_integer_linear_nonzero[OF twice, where C=B] by simp
  have identity: "(2 * of_int A * ?y + of_int B)^2 - of_int (B^2-4*A*C) =
      4 * of_int A * (of_int A * ?y^2 + of_int B * ?y + of_int C)"
    by (simp add: power2_eq_square algebra_simps)
  have square: "(2 * of_int A * ?y + of_int B)^2 = of_int (B^2-4*A*C)"
    using identity relation by simp
  have square_positive: "(0::real) < (2 * of_int A * ?y + of_int B)^2"
    using linear by simp
  have positive: "(0::real) < of_int (B^2-4*A*C)"
    by (subst square[symmetric], rule square_positive)
  have cast_positive: "(of_int (0::int)::real) < of_int (B^2-4*A*C)"
    using positive by simp
  show "A \<noteq> 0" by (rule leading)
  show "0 < B^2-4*A*C" using cast_positive by (simp only: of_int_less_iff)
  fix d :: int
  show "B^2-4*A*C \<noteq> d^2"
  proof
    assume equal: "B^2-4*A*C = d^2"
    have sq: "(2 * of_int A * ?y + of_int B)^2 = (of_int d :: real)^2"
      using square equal by simp
    have alternatives: "2 * of_int A * ?y + of_int B = (of_int d :: real) \<or>
        2 * of_int A * ?y + of_int B = -(of_int d :: real)"
      using sq by (simp only: power2_eq_iff)
    have left: "of_int (2*A) * ?y + of_int (B-d) \<noteq> (0::real)"
      by (rule y1_integer_linear_nonzero[OF twice])
    have right: "of_int (2*A) * ?y + of_int (B+d) \<noteq> (0::real)"
      by (rule y1_integer_linear_nonzero[OF twice])
    show False using alternatives left right by (simp add: algebra_simps)
  qed
qed

theorem y1_cf_periodic_requires_nonsquare_quadratic:
  assumes "0 < p"
    and periodic: "\<And>j. n \<le> j \<Longrightarrow> y1_cf_coefficient (j+p) = y1_cf_coefficient j"
  shows "\<exists>A B C :: int. A \<noteq> 0 \<and> 0 < B^2-4*A*C \<and>
    (\<forall>d::int. B^2-4*A*C \<noteq> d^2) \<and>
    of_int A * (quadratic_seed_output 1 0 2)^2 +
      of_int B * quadratic_seed_output 1 0 2 + of_int C = (0::real)"
proof -
  obtain A B C :: int where nz: "A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0" and rel:
    "of_int A * (quadratic_seed_output 1 0 2)^2 +
      of_int B * quadratic_seed_output 1 0 2 + of_int C = (0::real)"
    using y1_cf_periodic_coefficients_imply_quadratic[OF assms(1) periodic] by blast
  note discrim = y1_quadratic_relation_discriminant[OF nz rel]
  show ?thesis using discrim rel by blast
qed

text \<open>The following bounds track the actual integer coefficients through
one reciprocal backstep and through a finite continuant product.\<close>

lemma y1_cf_backstep_height:
  fixes A B C a M H :: int
  assumes size: "1 \<le> M" "0 \<le> H"
    and input: "\<bar>a\<bar> \<le> M" "\<bar>A\<bar> \<le> H" "\<bar>B\<bar> \<le> H" "\<bar>C\<bar> \<le> H"
  shows "\<bar>C\<bar> \<le> (M+1)^2*H"
    "\<bar>B-2*a*C\<bar> \<le> (M+1)^2*H"
    "\<bar>A-a*B+a^2*C\<bar> \<le> (M+1)^2*H"
proof -
  have nonneg: "0 \<le> M" "0 \<le> M*M" using size by (auto intro: mult_nonneg_nonneg)
  have ab: "\<bar>a*B\<bar> \<le> M*H"
    unfolding abs_mult by (rule mult_mono[OF input(1,3)]) (use size in auto)
  have ac: "\<bar>a*C\<bar> \<le> M*H"
    unfolding abs_mult by (rule mult_mono[OF input(1,4)]) (use size in auto)
  have aa: "\<bar>a*a\<bar> \<le> M*M"
    unfolding abs_mult by (rule mult_mono[OF input(1,1)]) (use size in auto)
  have aac: "\<bar>a^2*C\<bar> \<le> (M*M)*H"
  proof -
    have "\<bar>a*a\<bar>*\<bar>C\<bar> \<le> (M*M)*H"
      by (rule mult_mono[OF aa input(4)]) (use nonneg size in auto)
    then show ?thesis by (simp only: power2_eq_square abs_mult)
  qed
  have expansion: "(M+1)^2*H = H + 2*(M*H) + (M*M)*H"
    by (simp add: power2_eq_square algebra_simps)
  have positive: "0 \<le> M*H" "0 \<le> (M*M)*H"
    using nonneg size by (auto intro: mult_nonneg_nonneg)
  have middle: "\<bar>B-2*a*C\<bar> \<le> \<bar>B\<bar> + 2*\<bar>a*C\<bar>"
    using abs_triangle_ineq4[of B "2*a*C"] by (simp add: abs_mult mult.assoc)
  have last: "\<bar>A-a*B+a^2*C\<bar> \<le> \<bar>A\<bar> + \<bar>a*B\<bar> + \<bar>a^2*C\<bar>"
    using abs_triangle_ineq[of "A-a*B" "a^2*C"] abs_triangle_ineq4[of A "a*B"] by linarith
  show "\<bar>C\<bar> \<le> (M+1)^2*H" using input(4) positive expansion by linarith
  show "\<bar>B-2*a*C\<bar> \<le> (M+1)^2*H" using middle input(3) ac positive expansion by linarith
  show "\<bar>A-a*B+a^2*C\<bar> \<le> (M+1)^2*H" using last input(2) ab aac positive expansion by linarith
qed

lemma y1_cf_continuant_height:
  fixes M :: int
  assumes size: "1 \<le> M"
    and digits: "\<And>j. n \<le> j \<Longrightarrow> j < n+p \<Longrightarrow> \<bar>y1_cf_coefficient j\<bar> \<le> M"
    and matrix: "y1_cf_continuant n p = Ordered_Matrix2 A B C D"
  shows "\<bar>A\<bar> \<le> (M+1)^p \<and> \<bar>B\<bar> \<le> (M+1)^p \<and>
    \<bar>C\<bar> \<le> (M+1)^p \<and> \<bar>D\<bar> \<le> (M+1)^p"
  using digits matrix
proof (induction p arbitrary: n A B C D)
  case 0
  then show ?case by (simp add: ordered_matrix2_identity_def)
next
  case (Suc p)
  obtain E F G H where tail: "y1_cf_continuant (Suc n) p = Ordered_Matrix2 E F G H"
    by (cases "y1_cf_continuant (Suc n) p") auto
  have tail_digits: "\<bar>y1_cf_coefficient j\<bar> \<le> M" if "Suc n \<le> j" "j < Suc n+p" for j
    by (rule Suc.prems(1)) (use that in arith)+
  have tail_bound: "\<bar>E\<bar> \<le> (M+1)^p" "\<bar>F\<bar> \<le> (M+1)^p"
    "\<bar>G\<bar> \<le> (M+1)^p" "\<bar>H\<bar> \<le> (M+1)^p"
    using Suc.IH[OF tail_digits tail] by blast+
  have digit: "\<bar>y1_cf_coefficient n\<bar> \<le> M" by (rule Suc.prems(1)) simp_all
  have nonneg: "0 \<le> M" "0 \<le> (M+1)^p" using size by (auto intro: zero_le_power)
  have first: "\<bar>y1_cf_coefficient n*E\<bar> \<le> M*(M+1)^p"
    unfolding abs_mult by (rule mult_mono[OF digit tail_bound(1)]) (use nonneg in auto)
  have second: "\<bar>y1_cf_coefficient n*F\<bar> \<le> M*(M+1)^p"
    unfolding abs_mult by (rule mult_mono[OF digit tail_bound(2)]) (use nonneg in auto)
  have step: "(M+1)^(Suc p) = M*(M+1)^p + (M+1)^p"
    by (simp only: power_Suc distrib_right mult_1_left)
  have first_sum: "\<bar>y1_cf_coefficient n*E+G\<bar> \<le> (M+1)^(Suc p)"
    unfolding step by (rule order_trans[OF abs_triangle_ineq[of "y1_cf_coefficient n*E" G]
      add_mono[OF first tail_bound(3)]])
  have second_sum: "\<bar>y1_cf_coefficient n*F+H\<bar> \<le> (M+1)^(Suc p)"
    unfolding step by (rule order_trans[OF abs_triangle_ineq[of "y1_cf_coefficient n*F" H]
      add_mono[OF second tail_bound(4)]])
  have grow: "(M+1)^p \<le> (M+1)^(Suc p)"
    unfolding step using mult_nonneg_nonneg[OF nonneg(1,2)] by simp
  note lower_left = order_trans[OF tail_bound(1) grow]
  note lower_right = order_trans[OF tail_bound(2) grow]
  have components: "A = y1_cf_coefficient n*E+G \<and> B = y1_cf_coefficient n*F+H \<and> C=E \<and> D=F"
    using Suc.prems(2)[symmetric] by (simp add: tail)
  then show ?case using first_sum second_sum lower_left lower_right by simp
qed

lemma y1_cf_back_to_output_height:
  fixes A B C H M :: int
  assumes size: "1 \<le> M" "0 \<le> H"
    and digits: "\<And>j. j < n \<Longrightarrow> \<bar>y1_cf_coefficient j\<bar> \<le> M"
    and input: "\<bar>A\<bar> \<le> H" "\<bar>B\<bar> \<le> H" "\<bar>C\<bar> \<le> H"
    and nz: "A \<noteq> 0 \<or> B \<noteq> 0 \<or> C \<noteq> 0"
    and rel: "of_int A * (y1_cf_complete n)^2 + of_int B * y1_cf_complete n + of_int C = 0"
  shows "\<exists>U V W :: int. (U \<noteq> 0 \<or> V \<noteq> 0 \<or> W \<noteq> 0) \<and>
    of_int U * (quadratic_seed_output 1 0 2)^2 +
      of_int V * quadratic_seed_output 1 0 2 + of_int W = 0 \<and>
    \<bar>U\<bar> \<le> ((M+1)^2)^n*H \<and> \<bar>V\<bar> \<le> ((M+1)^2)^n*H \<and> \<bar>W\<bar> \<le> ((M+1)^2)^n*H"
  using size(2) digits input nz rel
proof (induction n arbitrary: A B C H)
  case 0
  then show ?case by (intro exI[of _ A] exI[of _ B] exI[of _ C]) simp
next
  case (Suc n)
  let ?a = "y1_cf_coefficient n"
  let ?K = "(M+1)^2"
  have pos: "0 \<le> ?K*H" by (rule mult_nonneg_nonneg[OF zero_le_power2 Suc.prems(1)])
  have prefix: "\<bar>y1_cf_coefficient j\<bar> \<le> M" if "j < n" for j
    by (rule Suc.prems(2)) (use that in simp)
  have last: "\<bar>?a\<bar> \<le> M" by (rule Suc.prems(2)) simp
  note bounds = y1_cf_backstep_height[OF size(1) Suc.prems(1) last Suc.prems(3-5)]
  note nonzero = y1_cf_backward_coefficients_nonzero[OF Suc.prems(6), of "?a"]
  note step = y1_cf_quadratic_backstep[OF Suc.prems(7)]
  show ?case using Suc.IH[OF pos prefix bounds nonzero step]
    by (simp only: power_Suc2 mult.assoc)
qed

theorem y1_cf_periodic_height:
  fixes M :: int
  assumes size: "1 \<le> M" and start: "1 \<le> n" and positive: "0 < p"
    and digits: "\<And>j. j < n+p \<Longrightarrow> \<bar>y1_cf_coefficient j\<bar> \<le> M"
    and periodic: "\<And>j. n \<le> j \<Longrightarrow> y1_cf_coefficient (j+p) = y1_cf_coefficient j"
  defines "bound \<equiv> ((M+1)^2)^n * (2*(M+1)^p)"
  shows "\<exists>U V W :: int. U \<noteq> 0 \<and>
    of_int U * (quadratic_seed_output 1 0 2)^2 +
      of_int V * quadratic_seed_output 1 0 2 + of_int W = 0 \<and>
    \<bar>U\<bar> \<le> bound \<and> \<bar>V\<bar> \<le> bound \<and> \<bar>W\<bar> \<le> bound"
proof -
  obtain A B C D where matrix: "y1_cf_continuant n p = Ordered_Matrix2 A B C D"
    by (cases "y1_cf_continuant n p") auto
  have lower: "1 \<le> C" by (rule y1_cf_continuant_lower_left[OF start positive matrix])
  have repeated: "y1_cf_complete (n+p) = y1_cf_complete n"
    by (rule y1_cf_periodic_coefficients_repeat_quotient[OF periodic])
  note poly = y1_cf_fixed_matrix_relation[OF matrix repeated]
  let ?K = "(M+1)^p"
  have pd: "\<bar>y1_cf_coefficient j\<bar> \<le> M" if "n \<le> j" "j < n+p" for j
    by (rule digits[OF that(2)])
  have prefix: "\<bar>y1_cf_coefficient j\<bar> \<le> M" if "j < n" for j
    by (rule digits) (use that in arith)
  have bounds: "\<bar>A\<bar> \<le> ?K" "\<bar>B\<bar> \<le> ?K" "\<bar>C\<bar> \<le> ?K" "\<bar>D\<bar> \<le> ?K"
    using y1_cf_continuant_height[OF size pd matrix] by auto
  have pos: "0 \<le> 2*?K" using bounds(1) by linarith
  have initial: "\<bar>C\<bar> \<le> 2*?K" "\<bar>D-A\<bar> \<le> 2*?K" "\<bar>-B\<bar> \<le> 2*?K"
    using bounds abs_triangle_ineq4[of D A] by linarith+
  have nz: "C \<noteq> 0 \<or> D-A \<noteq> 0 \<or> -B \<noteq> 0" using lower by auto
  obtain U V W :: int where joint: "U \<noteq> 0 \<or> V \<noteq> 0 \<or> W \<noteq> 0"
    and rel: "of_int U * (quadratic_seed_output 1 0 2)^2 +
      of_int V * quadratic_seed_output 1 0 2 + of_int W = 0"
    and small: "\<bar>U\<bar> \<le> bound" "\<bar>V\<bar> \<le> bound" "\<bar>W\<bar> \<le> bound"
    unfolding bound_def using y1_cf_back_to_output_height[OF size pos prefix initial nz poly] by blast
  note leading = y1_quadratic_relation_discriminant(1)[OF joint rel]
  show ?thesis by (intro exI[of _ U] exI[of _ V] exI[of _ W] conjI) (use leading rel small in auto)
qed

ML \<open>
  val checked = @{thms y1_cf_fixed_matrix_relation y1_cf_back_to_output_height y1_cf_periodic_height
    y1_cf_backstep_height y1_cf_continuant_height y1_cf_continuant_nonnegative y1_cf_continuant_lower_left
    y1_cf_step_homogeneous y1_cf_continuant_transport y1_cf_repeated_quotient_quadratic
    y1_cf_backward_coefficients_nonzero y1_cf_quadratic_backstep y1_cf_quadratic_back_to_output
    y1_cf_periodic_coefficients_imply_quadratic y1_integer_linear_nonzero
    y1_quadratic_relation_discriminant y1_cf_periodic_requires_nonsquare_quadratic};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 continuant relation";
\<close>
end
