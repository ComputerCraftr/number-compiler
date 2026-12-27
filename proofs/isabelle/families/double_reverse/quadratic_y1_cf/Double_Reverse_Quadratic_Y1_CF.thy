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

text \<open>These brackets use the actual scaled square-root prefix and its
threshold-mask prefix at any requested precision. They do not assume an
integer cell; the caller checks that guard before extracting a coefficient.\<close>
lemma y1_cf_source_prefix_bracket:
  "(20 * of_int (floor (10^n * (2*sqrt 2))) -
      99 * real (height_prefix 1 n)) / (5*10^n) \<le> y1_cf_complete 0"
  "y1_cf_complete 0 \<le>
    (20 * of_int (floor (10^n * (2*sqrt 2))) -
      99 * real (height_prefix 1 n) + 9) / (5*10^n)"
proof -
  let ?x = "2 * sqrt 2"
  let ?k = "of_int (floor (10^n * ?x))"
  let ?m = "real (height_prefix 1 n)"
  have pos: "(0::real) < 10^n" by simp
  have integer: "?x = 0 + (?k + frac (10^n * ?x)) / 10^n"
    unfolding frac_def using pos by (simp add: field_simps)
  have mask: "height_mask 1 =
      (?m + field_value (threshold5_digit \<circ> source_digit (10^n * ?x))/10) /
        (10*10^n)"
    using mask_prefix_remainder[where i=1 and n=n] by simp
  have affine: "quadratic_seed_output 1 0 2 = 4*?x - 0 - 198*height_mask 1"
    using quadratic_Y1_affine by simp
  note bounds = coupled_prefix_real[OF affine integer mask]
  show "(20 * ?k - 99 * ?m) / (5*10^n) \<le> y1_cf_complete 0"
    using bounds(1) by simp
  show "y1_cf_complete 0 \<le> (20 * ?k - 99 * ?m + 9) / (5*10^n)"
    using bounds(2) by simp
qed

text \<open>The scan chooses each digit from the lower endpoint. It refuses
before taking a reciprocal whenever the source interval does not lie strictly
inside that digit's integer cell.\<close>
fun y1_cf_guarded_scan :: "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
    (int list \<times> real \<times> real) option" where
  "y1_cf_guarded_scan 0 lo hi = Some ([],lo,hi)"
| "y1_cf_guarded_scan (Suc k) lo hi =
    (let a = floor lo in
      if of_int a < lo \<and> hi < of_int a + 1 then
        map_option (\<lambda>(digits,l,h). (a#digits,l,h))
          (y1_cf_guarded_scan k (inverse (hi-of_int a)) (inverse (lo-of_int a)))
      else None)"

lemma y1_cf_guarded_scan_sound:
  assumes bounds: "lo \<le> y1_cf_complete j" "y1_cf_complete j \<le> hi"
    and accepted: "y1_cf_guarded_scan k lo hi = Some (digits,l,h)"
  shows "digits = map y1_cf_coefficient [j..<j+k] \<and>
    l \<le> y1_cf_complete (j+k) \<and> y1_cf_complete (j+k) \<le> h"
  using bounds accepted
proof (induction k arbitrary: j lo hi digits l h)
  case 0
  then show ?case by simp_all
next
  case (Suc k)
  let ?a = "floor lo"
  let ?l = "inverse (hi-of_int ?a)"
  let ?h = "inverse (lo-of_int ?a)"
  have guard: "of_int ?a < lo" "hi < of_int ?a + 1"
    using Suc.prems(3) by (auto simp: Let_def split: if_splits option.splits prod.splits)
  obtain ds ll hh where tail: "y1_cf_guarded_scan k ?l ?h = Some (ds,ll,hh)"
    and result: "digits = ?a#ds" "l = ll" "h = hh"
    using Suc.prems(3) guard by (auto simp: Let_def split: option.splits prod.splits)
  note step = y1_cf_guarded_interval_step[OF guard Suc.prems(1,2)]
  note ih = Suc.IH[OF step(4,5) tail]
  have indices: "[j..<j+Suc k] = j#[Suc j..<Suc j+k]"
    by (subst upt_conv_Cons) simp_all
  show ?case
    apply (subst indices)
    using result step(1) ih by simp
qed

text \<open>Any convergent source enclosures eventually fund every fixed
finite scan. Coefficients appear in this proof only as the limit's cell;
the scan itself selects its digits from the supplied lower endpoint.\<close>
theorem y1_cf_guarded_scan_eventually:
  fixes lower upper :: "nat \<Rightarrow> real"
  assumes low_limit: "(lower \<longlongrightarrow> y1_cf_complete j) sequentially"
    and high_limit: "(upper \<longlongrightarrow> y1_cf_complete j) sequentially"
    and bounds: "eventually (\<lambda>n. lower n \<le> y1_cf_complete j \<and>
      y1_cf_complete j \<le> upper n) sequentially"
  shows "eventually (\<lambda>n. \<exists>digits l h.
    y1_cf_guarded_scan k (lower n) (upper n) = Some (digits,l,h)) sequentially"
  using low_limit high_limit bounds
proof (induction k arbitrary: j lower upper)
  case 0
  then show ?case by simp
next
  case (Suc k)
  let ?a = "y1_cf_coefficient j"
  let ?x = "y1_cf_complete j"
  let ?lo = "\<lambda>n. inverse (upper n - of_int ?a)"
  let ?hi = "\<lambda>n. inverse (lower n - of_int ?a)"
  have cell: "of_int ?a < ?x" "?x < of_int ?a+1"
    by (rule y1_cf_coefficient_bounds)+
  have lo_above: "eventually (\<lambda>n. of_int ?a < lower n) sequentially"
    by (rule order_tendstoD(1)[OF Suc.prems(1) cell(1)])
  have lo_below: "eventually (\<lambda>n. lower n < of_int ?a+1) sequentially"
    by (rule order_tendstoD(2)[OF Suc.prems(1) cell(2)])
  have hi_below: "eventually (\<lambda>n. upper n < of_int ?a+1) sequentially"
    by (rule order_tendstoD(2)[OF Suc.prems(2) cell(2)])
  have guards: "eventually (\<lambda>n. floor (lower n) = ?a \<and>
      of_int ?a < lower n \<and> upper n < of_int ?a+1) sequentially"
  proof -
    have "eventually (\<lambda>n. of_int ?a < lower n \<and>
        lower n < of_int ?a+1 \<and> upper n < of_int ?a+1) sequentially"
      using lo_above lo_below hi_below by eventually_elim auto
    then show ?thesis
      by eventually_elim (meson floor_unique less_imp_le)
  qed
  have nz: "?x - of_int ?a \<noteq> 0" using cell(1) by linarith
  have next_eq: "y1_cf_complete (Suc j) = inverse (?x - of_int ?a)"
    by (simp only: y1_cf_complete.simps frac_def y1_cf_coefficient_def)
  have lo_limit: "(?lo \<longlongrightarrow> y1_cf_complete (Suc j)) sequentially"
    unfolding next_eq by (intro tendsto_inverse tendsto_diff Suc.prems(2) tendsto_const nz)
  have hi_limit: "(?hi \<longlongrightarrow> y1_cf_complete (Suc j)) sequentially"
    unfolding next_eq by (intro tendsto_inverse tendsto_diff Suc.prems(1) tendsto_const nz)
  have next_bounds: "eventually (\<lambda>n. ?lo n \<le> y1_cf_complete (Suc j) \<and>
      y1_cf_complete (Suc j) \<le> ?hi n) sequentially"
    using guards Suc.prems(3)
  proof eventually_elim
    fix n assume g: "floor (lower n) = ?a \<and> of_int ?a < lower n \<and> upper n < of_int ?a+1"
      and b: "lower n \<le> ?x \<and> ?x \<le> upper n"
    note step = y1_cf_guarded_interval_step[where a="?a" and lo="lower n" and hi="upper n" and n=j]
    show "?lo n \<le> y1_cf_complete (Suc j) \<and> y1_cf_complete (Suc j) \<le> ?hi n"
      using step g b by blast
  qed
  have tail: "eventually (\<lambda>n. \<exists>digits l h.
      y1_cf_guarded_scan k (?lo n) (?hi n) = Some (digits,l,h)) sequentially"
    by (rule Suc.IH[OF lo_limit hi_limit next_bounds])
  show ?case using guards tail
    by eventually_elim (auto simp: Let_def split: prod.splits)
qed

theorem y1_cf_source_scan_eventually:
  "eventually (\<lambda>n. \<exists>digits l h.
    y1_cf_guarded_scan k
      ((20 * of_int (floor (10^n * (2*sqrt 2))) - 99 * real (height_prefix 1 n)) / (5*10^n))
      ((20 * of_int (floor (10^n * (2*sqrt 2))) - 99 * real (height_prefix 1 n) + 9) / (5*10^n))
      = Some (digits,l,h)) sequentially"
proof -
  let ?lo = "\<lambda>n. (20 * of_int (floor (10^n * (2*sqrt 2))) -
    99 * real (height_prefix 1 n)) / (5*10^n)"
  let ?hi = "\<lambda>n. (20 * of_int (floor (10^n * (2*sqrt 2))) -
    99 * real (height_prefix 1 n) + 9) / (5*10^n)"
  let ?w = "\<lambda>n. (9/5::real) / 10^n"
  let ?x = "y1_cf_complete 0"
  have bounds: "?lo n \<le> ?x" "?x \<le> ?hi n" for n
    by (rule y1_cf_source_prefix_bracket)+
  have width: "?hi n - ?lo n = ?w n" for n
    by (simp add: add_divide_distrib divide_divide_eq_right divide_divide_eq_left)
  have wlimit: "(?w \<longlongrightarrow> 0) sequentially"
    by (rule LIMSEQ_divide_realpow_zero) simp
  have low_outer: "((\<lambda>n. ?x - ?w n) \<longlongrightarrow> ?x) sequentially"
    using tendsto_diff[OF tendsto_const wlimit] by simp
  have high_outer: "((\<lambda>n. ?x + ?w n) \<longlongrightarrow> ?x) sequentially"
    using tendsto_add[OF tendsto_const wlimit] by simp
  have low_limit: "(?lo \<longlongrightarrow> ?x) sequentially"
  proof (rule tendsto_sandwich[OF _ _ low_outer tendsto_const])
    show "eventually (\<lambda>n. ?x - ?w n \<le> ?lo n) sequentially"
    proof (rule always_eventually, intro allI)
      fix n show "?x - ?w n \<le> ?lo n" using bounds(2)[of n] width[of n] by linarith
    qed
    show "eventually (\<lambda>n. ?lo n \<le> ?x) sequentially"
      by (rule always_eventually) (rule allI, rule bounds(1))
  qed
  have high_limit: "(?hi \<longlongrightarrow> ?x) sequentially"
  proof (rule tendsto_sandwich[OF _ _ tendsto_const high_outer])
    show "eventually (\<lambda>n. ?x \<le> ?hi n) sequentially"
      by (rule always_eventually) (rule allI, rule bounds(2))
    show "eventually (\<lambda>n. ?hi n \<le> ?x + ?w n) sequentially"
    proof (rule always_eventually, intro allI)
      fix n show "?hi n \<le> ?x + ?w n" using bounds(1)[of n] width[of n] by linarith
    qed
  qed
  have enclosed: "eventually (\<lambda>n. ?lo n \<le> ?x \<and> ?x \<le> ?hi n) sequentially"
    by (rule always_eventually) (rule allI, rule conjI, rule bounds(1), rule bounds(2))
  show ?thesis by (rule y1_cf_guarded_scan_eventually[OF low_limit high_limit enclosed])
qed

ML \<open>
  val checked = @{thms y1_cf_complete_irrational y1_cf_remainder_positive
    y1_cf_never_terminates y1_cf_coefficient_bounds y1_cf_step
    y1_cf_guarded_interval_step y1_cf_guarded_next_coefficient
    y1_cf_source_prefix_bracket
    y1_cf_guarded_scan.simps y1_cf_guarded_scan_sound y1_cf_guarded_scan_eventually
    y1_cf_source_scan_eventually};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 continued-fraction source";
\<close>
end
