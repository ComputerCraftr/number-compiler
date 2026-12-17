theory Double_Reverse_Exact_Seeds
  imports Complex_Main
begin

text \<open>The integer root is taken after integer division. Scaling the
numerator or denominator first handles either sign of the coordinate.
The bounds are exactly those checked for an admitted prefix.\<close>

text \<open>In the repeating branch, a carry at place w removes 10w and
adds w/10. The geometric mask is a finite prefix and one cyclic word.\<close>

lemma rational_carry_field:
  fixes x a b s c :: real
  assumes "s > 0" "c > 1"
  shows "2 * (2*x - 10*((a*(c-1)+b)/(s*(c-1))) +
    ((a*(c-1)+b)/(s*(c-1)))/10) =
    2 * (2*x - (99/10)*(a/s + b/(s*(c-1))))"
proof -

  have mask: "(a*(c-1)+b)/(s*(c-1)) = a/s + b/(s*(c-1))"
    using assms by (auto simp: add_divide_distrib)
  have coeff: "\<And>z::real. 2*(2*x - 10*z + z/10) = 2*(2*x - (99/10)*z)"
    by (simp add: field_simps; algebra)
  show ?thesis by (simp only: mask coeff)
qed

lemma repeating_mask:
  fixes b c :: real
  assumes "c > 1"
  shows "b/(c-1) = (b + b/(c-1))/c"
proof -
  have nz: "c-1 \<noteq> 0" "c \<noteq> 0" using assms by linarith+
  have h: "b/(c-1)*(c-1) = b" using assms by simp
  have k: "b/(c-1)*c = b + b/(c-1)" using h[unfolded right_diff_distrib mult_1_right diff_eq_eq] .
  show ?thesis using k assms by (simp add: field_simps)
qed

lemma root_prefix_bounds:
  fixes p q r n :: nat
  assumes "q > 0"
  shows "(r^n \<le> p div q \<and> p div q < (Suc r)^n) =
    (r^n*q \<le> p \<and> p < (Suc r)^n*q)"
  by (simp only: less_eq_div_iff_mult_less_eq[OF assms] div_less_iff_less_mult[OF assms])

lemma scaled_root_prefix:
  fixes p q r n k :: nat
  assumes "q > 0" "r^n \<le> (p*10^(k*n)) div q"
    "(p*10^(k*n)) div q < (Suc r)^n"
  shows "r^n*q \<le> p*10^(k*n) \<and> p*10^(k*n) < (Suc r)^n*q"
  using root_prefix_bounds[OF assms(1), of r n "p*10^(k*n)"] assms by blast

lemma exact_power_branch:
  fixes p q n :: nat
  assumes "q > 0" "n > 0"
  shows "(p * 10^k)^n div q^n = (p^n * 10^(k*n)) div q^n"
  by (simp add: power_mult_distrib power_mult)

lemma finite_scale_tenths:
  fixes m s :: nat
  shows "(10*m div 10^(Suc s)) mod 10 = (m div 10^s) mod 10"
  by (simp add: power_Suc)

lemma even_cut_662:
  fixes orbit :: "nat \<Rightarrow> nat"
  assumes guard: "\<And>t. 16445 \<le> t \<Longrightarrow>
    (orbit (t+1728) div 10^661) mod 10 = (orbit t div 10^661) mod 10"
      and start: "8223 \<le> k"
  shows "(10*orbit (2*(k+864)) div 10^662) mod 10 =
         (10*orbit (2*k) div 10^662) mod 10"
proof -
  have h: "16445 \<le> 2*k" using start by linarith
  have d: "\<And>x::nat. (10*x div 10^662) mod 10 = (x div 10^661) mod 10"
    proof -
      have h: "(662::nat) = Suc 661" by simp
      show "\<And>x::nat. (10*x div 10^662) mod 10 = (x div 10^661) mod 10"
        by (simp only: h finite_scale_tenths)
    qed
  have eq: "2*(k+864) = 2*k+1728" by (simp add: distrib_left)
  show ?thesis by (simp only: d eq guard[OF h])
qed

text \<open>Four alternating rail phases are grouped in one block.
The executable guard supplies the premise for seed 196 at cut 5631.\<close>
lemma aligned_rail_196:
  fixes rail :: "nat \<Rightarrow> nat"
  assumes blocks: "\<And>b phase. phase < 4 \<Longrightarrow>
    rail (180000 + 4*(b+576) + phase) = rail (180000 + 4*b + phase)"
  shows "rail (180000 + t + 2304) = rail (180000 + t)"
proof -
  have a: "180000 + t + 2304 = 180000 + 4*(t div 4+576) + t mod 4"
    by (simp add: algebra_simps)
  have b: "180000 + t = 180000 + 4*(t div 4) + t mod 4"
    by (simp add: add.assoc)
  show ?thesis by (subst a, subst b, rule blocks, simp)
qed

ML \<open>
  val results = @{thms rational_carry_field repeating_mask root_prefix_bounds scaled_root_prefix exact_power_branch
    finite_scale_tenths even_cut_662 aligned_rail_196};
  val _ = if null (Thm_Deps.all_oracles results) andalso not (Thm_Deps.has_skip_proof results)
    then ()
    else error "Untrusted exact seed proof";
\<close>
end
