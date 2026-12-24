theory XOR_Reverse_Octal_Source_Irrational
  imports XOR_Reverse_Octal_Carry_Sync
begin

unbundle bit_operations_syntax

text \<open>Octal source digits and a two-period rationality bridge. The final
high-tail theorem retains explicit source-stream and output-stream bindings;
it is not yet a refinement of the executable band issuer.\<close>

definition octal_tail_frac :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "octal_tail_frac x n = frac (8^n * x)"

definition octal_source_digit :: "real \<Rightarrow> nat \<Rightarrow> nat" where
  "octal_source_digit x n = nat (floor (8 * octal_tail_frac x n))"

lemma octal_tail_frac_bounds: "0 \<le> octal_tail_frac x n" "octal_tail_frac x n < 1"
  unfolding octal_tail_frac_def by (simp_all add: frac_lt_1)

lemma octal_source_floor:
  "of_nat (octal_source_digit x n) \<le> 8 * octal_tail_frac x n"
  "8 * octal_tail_frac x n < of_nat (octal_source_digit x n) + 1"
proof -
  have nonneg: "0 \<le> floor (8 * octal_tail_frac x n)"
    by (simp add: le_floor_iff octal_tail_frac_bounds)
  have e: "real (octal_source_digit x n) = of_int (floor (8 * octal_tail_frac x n))"
    unfolding octal_source_digit_def by (rule of_nat_nat[OF nonneg])
  show "of_nat (octal_source_digit x n) \<le> 8 * octal_tail_frac x n"
    "8 * octal_tail_frac x n < of_nat (octal_source_digit x n) + 1"
    unfolding e using floor_correct[of "8 * octal_tail_frac x n"] by auto
qed

lemma octal_source_digit_bound: "octal_source_digit x n < 8"
  using octal_source_floor(1)[of x n] octal_tail_frac_bounds(2)[of x n] by linarith

lemma octal_tail_shift:
  "octal_tail_frac x (Suc n) = 8 * octal_tail_frac x n - real (octal_source_digit x n)"
proof -
  have a: "frac (8^(Suc n) * x) = frac (8 * octal_tail_frac x n)"
  proof -
    have e: "8 * octal_tail_frac x n = 8^(Suc n)*x - of_int (8*floor (8^n*x))"
      by (simp add: octal_tail_frac_def frac_def algebra_simps)
    show ?thesis by (simp only: e frac_def floor_diff_of_int; simp)
  qed
  have eq: "floor (8 * octal_tail_frac x n) = int (octal_source_digit x n)"
    using octal_source_floor[of x n] by (intro floor_unique) simp_all
  show ?thesis unfolding octal_tail_frac_def[of x "Suc n"] a
    by (simp add: frac_def eq)
qed

lemma octal_two_periodic_fraction:
  assumes rep: "\<And>i. n \<le> i \<Longrightarrow> octal_source_digit x (i+2) = octal_source_digit x i"
  shows "octal_tail_frac x (n+2) = octal_tail_frac x n"
proof -
  let ?d = "octal_tail_frac x (n+2) - octal_tail_frac x n"
  have scale: "octal_tail_frac x (n+k+2) - octal_tail_frac x (n+k) = 8^k * ?d" for k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have digit: "octal_source_digit x (n+k+2) = octal_source_digit x (n+k)"
      by (rule rep) simp
    show ?case using Suc.IH
      by (simp only: add_Suc add_Suc_right octal_tail_shift digit power_Suc; linarith)
  qed
  have zero: "abs ?d = 0"
  proof (rule real_archimedian_rdiv_eq_0[where c=1])
    show "0 \<le> abs ?d" by simp
    fix m :: nat assume "0 < m"
    have small: "m \<le> (8::nat)^m" by (rule less_imp_le, rule power_gt_expt) simp
    have "real m \<le> real ((8::nat)^m)" using small by simp
    then have growth: "real m \<le> (8::real)^m" by simp
    have "real m * abs ?d \<le> 8^m * abs ?d"
      by (rule mult_right_mono[OF growth]) simp
    also have "... = abs (octal_tail_frac x (n+m+2) - octal_tail_frac x (n+m))"
      by (simp only: scale abs_mult; simp)
    also have "... \<le> 1" using octal_tail_frac_bounds[of x "n+m+2"]
      octal_tail_frac_bounds[of x "n+m"] by linarith
    finally show "real m * abs ?d \<le> 1" .
  qed
  then show ?thesis by simp
qed

lemma octal_two_periodic_source_rational:
  assumes rep: "\<And>i. n \<le> i \<Longrightarrow> octal_source_digit x (i+2) = octal_source_digit x i"
  shows "x \<in> \<rat>"
proof -
  have diff: "(8^(n+2)-8^n)*x =
      of_int (floor (8^(n+2)*x) - floor (8^n*x))"
    using octal_two_periodic_fraction[OF rep] unfolding octal_tail_frac_def frac_def
    by (simp add: algebra_simps; linarith)
  have lt: "(8::real)^n < 8^(n+2)" by (rule power_strict_increasing) simp_all
  have quotient: "x = of_int (floor (8^(n+2)*x) - floor (8^n*x)) / (8^(n+2)-8^n)"
    using diff lt by (simp add: nonzero_eq_divide_eq mult.commute)
  show ?thesis by (subst quotient) simp
qed

theorem octal_xor3_irrational_linked_high_tail_zero:
  fixes x :: real
  assumes irrational: "x \<notin> \<rat>"
    and source_link: "\<And>n. ds (offset+n) = octal_source_digit x n"
    and digits: "\<And>n. ds n < 8" and initial: "a \<le> b" "b < 3"
    and output_link: "\<And>n. output (offset+n) =
      (octal_product_digit 3 (ds n) (octal_carry_run 3 ds a n) XOR
       octal_product_digit 3 (ds n) (octal_carry_run 3 ds b n))"
  shows "\<exists>N. \<forall>n\<ge>N. output (offset+n) = 0"
proof -
  have periodic_rational: "x \<in> \<rat>"
    if periodic: "\<exists>N. \<forall>n\<ge>N. ds (n+2) = ds n"
  proof -
    obtain N where period: "\<forall>n\<ge>N. ds (n+2) = ds n" using periodic by blast
    have "octal_source_digit x (i+2) = octal_source_digit x i" if "N \<le> i" for i
      using period that source_link[of i] source_link[of "i+2"] by simp
    then show ?thesis by (rule octal_two_periodic_source_rational)
  qed
  obtain N where zero: "\<forall>n\<ge>N.
    (octal_product_digit 3 (ds n) (octal_carry_run 3 ds a n) XOR
     octal_product_digit 3 (ds n) (octal_carry_run 3 ds b n)) = 0"
    using octal_xor3_irrational_high_zero_conditional[
      where x=x and ds=ds and a=a and b=b, OF irrational periodic_rational digits initial] by blast
  show ?thesis
  proof (intro exI[of _ N] allI impI)
    fix n :: nat
    assume "N \<le> n"
    then show "output (offset+n) = 0"
      using zero output_link[of n] by auto
  qed
qed

ML \<open>
  val checked = @{thms octal_tail_frac_bounds octal_source_floor octal_source_digit_bound
    octal_tail_shift octal_two_periodic_fraction octal_two_periodic_source_rational
    octal_xor3_irrational_linked_high_tail_zero};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted octal irrational source facts";
\<close>

end
