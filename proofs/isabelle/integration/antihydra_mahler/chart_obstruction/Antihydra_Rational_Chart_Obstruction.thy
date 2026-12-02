theory Antihydra_Rational_Chart_Obstruction
  imports Antihydra.Antihydra_Affine_Certificate
begin

text \<open>The affine chart checker treats the quotient after choosing the
next bit as an arbitrary nonnegative rational. In the height coordinate
the guard for that branch is @{term "rat_of_nat (h mod (2 * B)) \<le> H"}.
An integer h gives the chart residue and its next high bit, while H is
the height in the rational relaxation. This model concerns that
relaxation only, not reachability of a literal machine state.\<close>

definition chart_delta :: "nat \<Rightarrow> int" where
  "chart_delta h = (if even h then 2 else -1)"

lemma chart_branch_floor:
  fixes h B :: nat
  shows "h mod (2 * B) = B * ((h div B) mod 2) + h mod B"
  using mod_mult2_eq[of h B 2] by (simp add: mult.commute)

fun chart_delta_sum :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "chart_delta_sum 0 h = 0"
| "chart_delta_sum (Suc n) h =
    chart_delta_sum n h + chart_delta (antihydra_h_iterate n h)"

fun chart_height :: "nat \<Rightarrow> nat \<Rightarrow> rat \<Rightarrow> rat" where
  "chart_height 0 h H = H"
| "chart_height (Suc n) h H =
    (3 * chart_height n h H - rat_of_nat (antihydra_h_iterate n h mod 2)) / 2"

lemma h_step_rational:
  "rat_of_nat (antihydra_h_step h) = (3 * rat_of_nat h - rat_of_nat (h mod 2)) / 2"
proof -
  have exact: "2 * int (antihydra_h_step h) = 3 * int h - int (h mod 2)"
    by (rule antihydra_h_step_exact)
  have scale: "(2::rat) * rat_of_int (int (antihydra_h_step h)) =
      3 * rat_of_int (int h) - rat_of_int (int (h mod 2))"
    using arg_cong[OF exact, where f=rat_of_int] by simp
  then show ?thesis by simp
qed

lemma physical_height_growth:
  assumes "h \<ge> 3"
  shows "h + n \<le> antihydra_h_iterate n h"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?u = "antihydra_h_iterate n h"
  have rem: "?u mod 2 \<le> 1" by simp
  have h_min: "3 \<le> ?u" using Suc.IH assms by arith
  have cast_bounds: "3 \<le> int ?u" "int (?u mod 2) \<le> 1" using h_min rem by simp_all
  have "2 * int (antihydra_h_step ?u) = 3 * int ?u - int (?u mod 2)"
    by (rule antihydra_h_step_exact)
  then have "int ?u + 1 \<le> int (antihydra_h_step ?u)"
    using cast_bounds by linarith
  then have "?u + 1 \<le> antihydra_h_step ?u" by simp
  then show ?case using Suc.IH by simp
qed

lemma chart_height_high:
  assumes "1 \<le> H"
  shows "H \<le> chart_height n h H"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?a = "rat_of_nat (antihydra_h_iterate n h mod 2)"
  have rem: "?a \<le> 1" by simp
  have "2 * H \<le> 3 * chart_height n h H - ?a"
    using rem Suc.IH assms by linarith
  then show ?case by (simp add: le_divide_eq)
qed

lemma one_less_dyadic_modulus:
  fixes b :: nat
  assumes "0 < b"
  shows "1 < (2^b :: nat)"
proof -
  obtain c where b: "b = Suc c" using assms by (cases b) auto
  have "0 < (2^c :: nat)" by simp
  then have "1 < 2 * (2^c :: nat)" by arith
  then show ?thesis by (simp add: b power_Suc)
qed

lemma phase_one_in_dyadic_fiber:
  fixes b h :: nat
  assumes positive: "0 < b"
  obtains k where "antihydra_h_iterate b (h + k * 2^b) mod 2^b = 1"
proof -
  let ?B = "2^b :: nat"
  let ?T = "antihydra_h_iterate b h"
  let ?d = "1 + ?B - ?T mod ?B"
  have base: "gcd (3::nat) 2 = 1" by (simp add: gcd_non_0_nat)
  have gcd: "gcd (3^b :: nat) (2^b) = 1" using base
    by (simp flip: coprime_iff_gcd_eq_1)
  obtain x y where xy: "(3^b :: nat) * x = ?B * y + 1"
    using bezout_nat[of "(3^b :: nat)" ?B] gcd by auto
  let ?k = "x * ?d"
  have product: "(3^b :: nat) * ?k = ?B * (y * ?d) + ?d"
  proof -
    have "(3^b :: nat) * ?k = ((3^b :: nat) * x) * ?d"
      by (rule mult.assoc[symmetric])
    also have "... = (?B * y + 1) * ?d" using xy by simp
    also have "... = ?B * (y * ?d) + ?d" by (simp add: distrib_right mult.assoc)
    finally show ?thesis .
  qed
  have bound: "?T mod ?B \<le> ?B" by simp
  have sum: "?T mod ?B + ?d = 1 + ?B" using bound by arith
  have B: "1 < ?B" by (rule one_less_dyadic_modulus[OF positive])
  have regroup: "?T + (3^b) * ?k = (?T + ?d) + ?B * (y * ?d)"
    using product by (simp add: ac_simps)
  have "(?T + (3^b) * ?k) mod ?B = (?T + ?d) mod ?B"
    by (simp only: regroup mod_mult_self2)
  also have "... = (?T mod ?B + ?d) mod ?B"
    by (rule mod_add_left_eq[symmetric])
  also have "... = (1 + ?B) mod ?B" by (simp only: sum)
  also have "... = 1" using mod_less[OF B] by (simp only: add.commute mod_add_self2)
  finally have residue: "(?T + (3^b) * ?k) mod ?B = 1" .
  have lift: "antihydra_h_iterate b (h + ?k * ?B) = ?T + ?k * 3^b"
    by (rule antihydra_h_iterate_dyadic_lift)
  have "antihydra_h_iterate b (h + ?k * ?B) mod ?B = 1"
    by (simp only: lift mult.commute[of "?k" "3^b"] residue)
  then show thesis by (rule that)
qed

lemma chart_coordinate_for_odd_tail [simp]:
  "antihydra_h_iterate n 1 = 1" "chart_delta_sum n 1 = - int n"
  by (induction n) (simp_all add: antihydra_h_step_def chart_delta_def)

theorem no_rational_dyadic_chart_barrier:
  fixes A :: "nat \<Rightarrow> rat \<Rightarrow> int \<Rightarrow> bool"
  assumes positive: "0 < b"
    and initial: "A (8 mod 2^b) 8 0"
    and safe: "\<And>r H L. A r H L \<Longrightarrow> 0 \<le> L"
    and branch: "\<And>h H L. A (h mod 2^b) H L \<Longrightarrow>
      rat_of_nat (h mod (2 * 2^b)) \<le> H \<Longrightarrow>
      A (antihydra_h_step h mod 2^b)
        ((3 * H - rat_of_nat (h mod 2)) / 2) (L + chart_delta h)"
  shows False
proof -
  let ?B = "2^b :: nat"
  have "0 < ?B" by simp
  then have bound: "1 \<le> 2 * ?B" by arith
  have "rat_of_nat 1 \<le> rat_of_nat (2 * ?B)" by (rule of_nat_mono[OF bound])
  then have one_high: "1 \<le> rat_of_nat (2 * ?B)" by (simp only: of_nat_1)
  have actual: "A (antihydra_h_iterate n 8 mod ?B)
      (rat_of_nat (antihydra_h_iterate n 8)) (chart_delta_sum n 8)" for n
  proof (induction n)
    case 0
    then show ?case using initial by simp
  next
    case (Suc n)
    have bound: "rat_of_nat (antihydra_h_iterate n 8 mod (2 * ?B)) \<le>
        rat_of_nat (antihydra_h_iterate n 8)" by simp
    show ?case using branch[OF Suc.IH bound] by (simp add: h_step_rational)
  qed
  have follow: "A (antihydra_h_iterate n h mod ?B) (chart_height n h H)
      (L + chart_delta_sum n h)"
      if entry: "A (h mod ?B) H L" and high: "rat_of_nat (2 * ?B) \<le> H"
      for h H L n
  proof (induction n)
    case 0
    then show ?case using entry by simp
  next
    case (Suc n)
    have unit: "1 \<le> H" by (rule order_trans[OF one_high high])
    have nondecreasing: "H \<le> chart_height n h H" by (rule chart_height_high[OF unit])
    have reduced: "antihydra_h_iterate n h mod (2 * ?B) \<le> 2 * ?B" by simp
    have modulus: "rat_of_nat (antihydra_h_iterate n h mod (2 * ?B))
        \<le> rat_of_nat (2 * ?B)" by (rule of_nat_mono[OF reduced])
    have bound: "rat_of_nat (antihydra_h_iterate n h mod (2 * ?B))
        \<le> chart_height n h H" using modulus high nondecreasing by linarith
    show ?case using branch[OF Suc.IH bound] by (simp add: add.assoc)
  qed
  let ?h = "antihydra_h_iterate (2 * ?B) 8"
  let ?L = "chart_delta_sum (2 * ?B) 8"
  have large_nat: "2 * ?B \<le> ?h"
    using physical_height_growth[of 8 "2 * ?B"] by arith
  have large: "rat_of_nat (2 * ?B) \<le> rat_of_nat ?h"
    by (rule of_nat_mono[OF large_nat])
  obtain k where phase: "antihydra_h_iterate b (?h + k * ?B) mod ?B = 1"
    using phase_one_in_dyadic_fiber[OF positive, of ?h] by blast
  have entry: "A ((?h + k * ?B) mod ?B) (rat_of_nat ?h) ?L"
    using actual[of "2 * ?B"] by simp
  let ?H = "chart_height b (?h + k * ?B) (rat_of_nat ?h)"
  let ?J = "?L + chart_delta_sum b (?h + k * ?B)"
  have phase_entry: "A 1 ?H ?J" using follow[OF entry large, of b] phase by simp
  have unit: "1 \<le> rat_of_nat ?h" by (rule order_trans[OF one_high large])
  have high: "rat_of_nat (2 * ?B) \<le> ?H"
    using chart_height_high[OF unit, of b "?h + k * ?B"] large by linarith
  have B: "1 < ?B" by (rule one_less_dyadic_modulus[OF positive])
  have entry_one: "A (1 mod ?B) ?H ?J" using phase_entry by (simp only: mod_less[OF B])
  have nonnegative: "0 \<le> ?J" by (rule safe[OF phase_entry])
  have after: "A 1 (chart_height (Suc (nat ?J)) 1 ?H) (?J - int (Suc (nat ?J)))"
    using follow[OF entry_one high, of "Suc (nat ?J)"]
    by (simp only: chart_coordinate_for_odd_tail mod_less[OF B] diff_conv_add_uminus)
  have "0 \<le> ?J - int (Suc (nat ?J))" by (rule safe[OF after])
  then show False using nonnegative by simp
qed

ML \<open>
  val checked = @{thms chart_branch_floor h_step_rational physical_height_growth chart_height_high
    phase_one_in_dyadic_fiber no_rational_dyadic_chart_barrier};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "unchecked Antihydra rational chart obstruction";
\<close>

end
