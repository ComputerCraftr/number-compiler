theory Double_Reverse_Exact_Seeds
  imports Main
begin

text \<open>The integer root is taken after integer division. Scaling the
numerator or denominator first handles either sign of the coordinate.
The bounds are exactly those checked for an admitted prefix.\<close>

text \<open>In the repeating branch, a carry at place w removes 10w and
adds w/10. The geometric mask is a finite prefix and one cyclic word.\<close>

lemma rational_carry_field:
  fixes x a b s c :: "'a :: field_char_0"
  assumes "s \<noteq> 0" "c \<noteq> 1"
  shows "2 * (2*x - 10*((a*(c-1)+b)/(s*(c-1))) +
    ((a*(c-1)+b)/(s*(c-1)))/10) =
    2 * (2*x - (99/10)*(a/s + b/(s*(c-1))))"
proof -
  have nz: "c - 1 \<noteq> 0" using assms(2) by simp
  have mask: "(a*(c-1)+b)/(s*(c-1)) = a/s + b/(s*(c-1))"
    using assms(1) nz by (simp add: field_simps)
  have coeff: "\<And>z::'a. 2*(2*x - 10*z + z/10) = 2*(2*x - (99/10)*z)"
    by (simp add: field_simps)
  show ?thesis by (simp only: mask coeff)
qed

lemma repeating_mask:
  fixes b c :: "'a :: field_char_0"
  assumes "c \<noteq> 1" "c \<noteq> 0"
  shows "b/(c-1) = (b + b/(c-1))/c"
proof -
  have nz: "c - 1 \<noteq> 0" using assms(1) by simp
  show ?thesis using nz assms(2) by (simp add: field_simps)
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

lemma decimal_shift_digit:
  fixes k m s :: nat
  shows "(10^k * m div 10^(k + s)) mod 10 = (m div 10^s) mod 10"
  by (simp add: power_add)

corollary finite_scale_tenths:
  fixes m s :: nat
  shows "(10*m div 10^(Suc s)) mod 10 = (m div 10^s) mod 10"
  using decimal_shift_digit[of 1 m s] by simp

lemma shifted_even_cut_periodic:
  fixes orbit :: "nat \<Rightarrow> nat" and start_t period cut k :: nat
  assumes guard: "\<And>t. start_t \<le> t \<Longrightarrow>
        (orbit (t + 2 * period) div 10^cut) mod 10 = (orbit t div 10^cut) mod 10"
      and start: "start_t \<le> 2 * k"
  shows "(10 * orbit (2 * (k + period)) div 10^(Suc cut)) mod 10 =
         (10 * orbit (2 * k) div 10^(Suc cut)) mod 10"
  using guard[OF start] by (simp add: finite_scale_tenths distrib_left)

lemma block_aligned_periodic:
  fixes f :: "nat \<Rightarrow> 'a" and base width blocks t :: nat
  assumes pos: "0 < width"
      and blocks: "\<And>b phase. phase < width \<Longrightarrow>
        f (base + width * (b + blocks) + phase) = f (base + width * b + phase)"
  shows "f (base + t + width * blocks) = f (base + t)"
proof -
  have a: "base + t + width * blocks = base + width * (t div width + blocks) + t mod width"
    by (simp add: distrib_left add_ac)
  have b: "base + t = base + width * (t div width) + t mod width"
    by (simp add: add_ac)
  show ?thesis by (subst a, subst b, rule blocks[OF mod_less_divisor[OF pos]])
qed

lemma pair_common_period:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> 'a" and pa pb P x y :: nat
  assumes d1: "pa dvd P" and d2: "pb dvd P"
      and red: "\<And>u v. f (u mod pa) (v mod pb) = f u v"
  shows "f (x + P) (y + P) = f x y"
proof -
  have m1: "(x + P) mod pa = x mod pa"
    using d1 by (metis dvd_eq_mod_eq_0 mod_add_right_eq add.right_neutral)
  have m2: "(y + P) mod pb = y mod pb"
    using d2 by (metis dvd_eq_mod_eq_0 mod_add_right_eq add.right_neutral)
  show ?thesis by (metis red m1 m2)
qed

text \<open>Conditional transfer lemma: assumes the integer seed-1 cut-662
guard as a premise (the all-future cut-662 guard is not yet discharged
in Isabelle). Seven finite witness ticks (16,444--18,174) are checked
in the tracked validation tests.\<close>
corollary even_cut_662:
  fixes orbit :: "nat \<Rightarrow> nat"
  assumes guard: "\<And>t. 16445 \<le> t \<Longrightarrow>
    (orbit (t+1728) div 10^661) mod 10 = (orbit t div 10^661) mod 10"
      and start: "8223 \<le> k"
  shows "(10*orbit (2*(k+864)) div 10^662) mod 10 =
         (10*orbit (2*k) div 10^662) mod 10"
proof -
  have p: "(2 :: nat) * 864 = 1728" and s: "(Suc 661 :: nat) = 662" by simp_all
  have t0: "16445 \<le> 2 * k" using start by simp
  have g: "\<And>t. 16445 \<le> t \<Longrightarrow>
    (orbit (t + 2 * 864) div 10 ^ 661) mod 10 = (orbit t div 10 ^ 661) mod 10"
    using guard by (simp only: p)
  have h: "(10 * orbit (2 * (k + 864)) div 10 ^ Suc 661) mod 10 =
           (10 * orbit (2 * k) div 10 ^ Suc 661) mod 10"
    by (rule shifted_even_cut_periodic[where orbit=orbit and start_t=16445 and period=864 and cut=661 and k=k, OF g t0])
  show ?thesis using h by (simp only: s)
qed

text \<open>Conditional transfer lemma: four alternating rail phases are grouped
in one block. Assumes the 576-block return at cut 5,631 as a premise;
the literal seed-196 entry to tick 180,000 is not yet discharged in
Isabelle (see \<open>devtools/verification/check_seed196_cut5631.py\<close>).\<close>
corollary aligned_rail_196:
  fixes rail :: "nat \<Rightarrow> nat"
  assumes blocks: "\<And>b phase. phase < 4 \<Longrightarrow>
    rail (180000 + 4*(b+576) + phase) = rail (180000 + 4*b + phase)"
  shows "rail (180000 + t + 2304) = rail (180000 + t)"
  using block_aligned_periodic[where f=rail and base=180000 and width=4 and blocks=576 and t=t]
    blocks by simp

ML \<open>
  val results = @{thms rational_carry_field repeating_mask root_prefix_bounds scaled_root_prefix
    exact_power_branch decimal_shift_digit finite_scale_tenths shifted_even_cut_periodic
    block_aligned_periodic pair_common_period even_cut_662 aligned_rail_196};
  val _ = if null (Thm_Deps.all_oracles results) andalso not (Thm_Deps.has_skip_proof results)
    then ()
    else error "Untrusted exact seed proof";
\<close>
end
