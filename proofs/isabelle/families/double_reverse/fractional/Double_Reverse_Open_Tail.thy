theory Double_Reverse_Open_Tail
  imports Double_Reverse_Seventh Complex_Main
begin

text \<open>Coordinates increase towards smaller decimal places. Each pass loses
one boundary cell on the open tail. The two-pass row at i therefore represents
the source centre i+1, exactly as in radix_window.root_even_band.\<close>

type_synonym digit_stream = "nat \<Rightarrow> nat"

definition tail_period :: "nat \<Rightarrow> nat \<Rightarrow> digit_stream \<Rightarrow> bool" where
  "tail_period p n x \<longleftrightarrow> (\<forall>i\<ge>n. x (i+p) = x i)"

definition tail_pass :: "bool \<Rightarrow> digit_stream \<Rightarrow> digit_stream" where
  "tail_pass right x i = (if right then double_reverse_first_pass_cell (x i) (x (Suc i))
    else double_reverse_first_pass_cell (x (Suc i)) (x i))"

lemma tail_pair_kernel:
  "tail_pass False (tail_pass True x) i =
    double_reverse_t2_digit (x i) (x (Suc i)) (x (Suc (Suc i)))"
  unfolding two_tick_digit_stencil[symmetric] tail_pass_def
    double_reverse_two_pass_cell_def double_reverse_first_pass_cell_def threshold5_digit_def
  by simp

lemma tail_pass_decimal: "tail_pass r x i < 10"
  by (simp add: tail_pass_def double_reverse_first_pass_cell_def)

lemma tail_balance:
  assumes "d < 10"
  shows "2*d + threshold5_digit a =
    double_reverse_first_pass_cell a d + 10 * threshold5_digit d"
  unfolding double_reverse_first_pass_cell_def threshold5_digit_def
  by (rule decimal_double_digit_carry[OF assms]) simp

lemma tail_inverse:
  assumes digits: "\<And>j. x j < 10"
  shows "x (Suc i) = (if r then tail_pass r x i div 2 +
    5 * (tail_pass r x (Suc i) mod 2)
    else tail_pass r x (Suc i) div 2 + 5 * (tail_pass r x i mod 2))"
proof -
  have lift: "d = double_reverse_first_pass_cell a d div 2 +
      5 * (double_reverse_first_pass_cell d b mod 2)"
    if "d < 10" "b < 10" for a d b
  proof -
    have parity: "double_reverse_first_pass_cell u v mod 2 = threshold5_digit u"
      if v: "v < 10" for u v
    proof -
      have two: "(2::nat) dvd 10" by simp
      have s: "threshold5_digit u < 2" by (simp add: threshold5_digit_def)
      show ?thesis unfolding double_reverse_first_pass_cell_def
        by (simp only: mod_mod_cancel[OF two]; simp add: s)
    qed
    have split: "double_reverse_first_pass_cell a d =
        2 * (double_reverse_first_pass_cell a d div 2) + threshold5_digit a"
      using div_mult_mod_eq[of "double_reverse_first_pass_cell a d" 2] parity[OF that(1), of a]
      by arith
    show ?thesis using tail_balance[OF that(1), of a] split parity[OF that(2), of d] by arith
  qed
  show ?thesis
  proof (cases r)
    case True
    show ?thesis unfolding tail_pass_def
      by (simp only: True if_True; rule lift[OF digits digits])
  next
    case False
    show ?thesis unfolding tail_pass_def
      by (simp only: False if_False; rule lift[OF digits digits])
  qed
qed

lemma tail_period_back:
  assumes digits: "\<And>j. x j < 10" and rep: "tail_period p n (tail_pass r x)"
  shows "tail_period p (Suc n) x"
proof (unfold tail_period_def, intro allI impI)
  fix j assume "Suc n \<le> j"
  then obtain i where j: "j = Suc i" and ge: "n \<le> i" by (cases j) auto
  have eq: "tail_pass r x (i+p) = tail_pass r x i"
    "tail_pass r x (Suc i+p) = tail_pass r x (Suc i)"
    using rep ge unfolding tail_period_def by (meson Suc_leD le_SucI)+
  have eq2: "tail_pass r x (Suc (i+p)) = tail_pass r x (Suc i)" using eq(2) by simp
  show "x (j+p) = x j"
    unfolding j add_Suc
    apply (subst tail_inverse[OF digits, where r=r and i="i+p"])
    apply (subst tail_inverse[OF digits, where r=r and i=i])
    by (simp only: eq(1) eq2)
qed

primrec tail_orbit :: "digit_stream \<Rightarrow> nat \<Rightarrow> digit_stream" where
  "tail_orbit x 0 = x"
| "tail_orbit x (Suc k) = tail_pass False (tail_pass True (tail_orbit x k))"

lemma tail_orbit_decimal:
  assumes "\<And>i. x i < 10"
  shows "tail_orbit x k i < 10"
  by (cases k) (simp_all add: assms tail_pass_decimal)

theorem tail_orbit_period_back:
  assumes digits: "\<And>i. x i < 10" and rep: "tail_period p n (tail_orbit x k)"
  shows "tail_period p (n+2*k) x"
  using rep
proof (induction k arbitrary: n)
  case 0 then show ?case by simp
next
  case (Suc k)
  have pair: "tail_period p n (tail_pass False (tail_pass True (tail_orbit x k)))"
    using Suc.prems by simp
  note prior = tail_period_back[OF tail_orbit_decimal[OF digits]
    tail_period_back[OF tail_pass_decimal pair]]
  show ?case using Suc.IH[OF prior] by simp
qed

definition tail_frac :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "tail_frac x n = frac (10^n * x)"

definition source_digit :: "real \<Rightarrow> digit_stream" where
  "source_digit x n = nat (floor (10 * tail_frac x n))"

lemma tail_frac_bounds: "0 \<le> tail_frac x n" "tail_frac x n < 1"
  unfolding tail_frac_def by (simp_all add: frac_lt_1)

lemma source_floor:
  "of_nat (source_digit x n) \<le> 10 * tail_frac x n"
  "10 * tail_frac x n < of_nat (source_digit x n) + 1"
proof -
  have nonneg: "0 \<le> floor (10 * tail_frac x n)"
    by (simp add: le_floor_iff tail_frac_bounds)
  have e: "real (source_digit x n) = of_int (floor (10 * tail_frac x n))"
    unfolding source_digit_def by (rule of_nat_nat[OF nonneg])
  show "of_nat (source_digit x n) \<le> 10 * tail_frac x n"
    "10 * tail_frac x n < of_nat (source_digit x n) + 1"
    unfolding e using floor_correct[of "10 * tail_frac x n"] by auto
qed

lemma source_digit_bound: "source_digit x n < 10"
  using source_floor(1)[of x n] tail_frac_bounds(2)[of x n] by linarith

lemma tail_shift:
  "tail_frac x (Suc n) = 10 * tail_frac x n - real (source_digit x n)"
proof -
  have a: "frac (10^(Suc n) * x) = frac (10 * tail_frac x n)"
  proof -
    have e: "10 * tail_frac x n = 10^(Suc n)*x - of_int (10*floor (10^n*x))"
      by (simp add: tail_frac_def frac_def algebra_simps)
    show ?thesis by (simp only: e frac_def floor_diff_of_int; simp)
  qed
  have eq: "floor (10 * tail_frac x n) = int (source_digit x n)"
    using source_floor[of x n] by (intro floor_unique) simp_all
  show ?thesis unfolding tail_frac_def[of x "Suc n"] a
    by (simp add: frac_def eq)
qed

lemma source_digit_position:
  "int (source_digit x n) = floor (10^(Suc n) * x) mod 10"
proof -
  have e: "floor (10 * tail_frac x n) = int (source_digit x n)"
    using source_floor[of x n] by (intro floor_unique) simp_all
  have eq: "10^(Suc n)*x = 10*tail_frac x n + of_int (10*floor (10^n*x))"
    unfolding tail_frac_def frac_def by (simp add: algebra_simps)
  have small: "int (source_digit x n) < 10" using source_digit_bound[of x n] by simp
  have reduce: "int (source_digit x n) mod 10 = int (source_digit x n)"
    by (rule mod_pos_pos_trivial[OF _ small]) simp
  show ?thesis by (simp only: eq floor_add_int[symmetric] e; simp add: reduce)
qed

lemma periodic_fraction:
  assumes rep: "tail_period p n (source_digit x)"
  shows "tail_frac x (n+p) = tail_frac x n"
proof -
  let ?d = "tail_frac x (n+p) - tail_frac x n"
  have scale: "tail_frac x (n+k+p) - tail_frac x (n+k) = 10^k * ?d" for k
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have digit: "source_digit x (n+k+p) = source_digit x (n+k)"
      using rep unfolding tail_period_def by simp
    show ?case using Suc.IH by (simp only: add_Suc add_Suc_right tail_shift digit power_Suc; linarith)
  qed
  have zero: "abs ?d = 0"
  proof (rule real_archimedian_rdiv_eq_0[where c=1])
    show "0 \<le> abs ?d" by simp
    fix m :: nat assume "0 < m"
    have small: "m \<le> (10::nat)^m" by (rule less_imp_le, rule power_gt_expt) simp
    have "real m \<le> real ((10::nat)^m)" using small by simp
    then have growth: "real m \<le> (10::real)^m" by simp
    have "real m * abs ?d \<le> 10^m * abs ?d"
      by (rule mult_right_mono[OF growth]) simp
    also have "... = abs (tail_frac x (n+m+p) - tail_frac x (n+m))"
      by (simp only: scale abs_mult; simp)
    also have "... \<le> 1" using tail_frac_bounds[of x "n+m+p"] tail_frac_bounds[of x "n+m"]
      by linarith
    finally show "real m * abs ?d \<le> 1" .
  qed
  then show ?thesis by simp
qed

lemma periodic_source_rational:
  assumes rep: "tail_period p n (source_digit x)" and pos: "0 < p"
  shows "x \<in> \<rat>"
proof -
  have diff: "(10^(n+p)-10^n)*x =
      of_int (floor (10^(n+p)*x) - floor (10^n*x))"
    using periodic_fraction[OF rep] unfolding tail_frac_def frac_def
    by (simp add: algebra_simps; linarith)
  have lt: "(10::real)^n < 10^(n+p)" by (rule power_strict_increasing) (simp_all add: pos)
  have quotient: "x = of_int (floor (10^(n+p)*x) - floor (10^n*x)) / (10^(n+p)-10^n)"
    using diff lt by (simp add: nonzero_eq_divide_eq mult.commute)
  show ?thesis by (subst quotient) simp
qed

lemma ratio_fraction:
  fixes a q :: nat
  assumes "0 < q"
  shows "frac (real a / real q) = real (a mod q) / real q"
proof -
  have total: "real (a mod q) + real (a div q) * real q = real a"
    by (simp only: of_nat_mult[symmetric] of_nat_add[symmetric] mod_div_mult_eq)
  show ?thesis using total assms
    by (simp add: frac_def floor_divide_of_nat_eq field_simps; linarith)
qed

lemma rational_source_cycle:
  fixes a q :: nat
  assumes pos: "0 < q"
  shows "\<exists>n p. 0 < p \<and> tail_period p n (source_digit (real a / real q))"
proof -
  let ?x = "real a / real q"
  let ?f = "tail_frac ?x"
  have finite_range: "finite (range ?f)"
  proof (rule finite_subset[of _ "(\<lambda>r. real r / real q) ` {..<q}"])
    show "range ?f \<subseteq> (\<lambda>r. real r / real q) ` {..<q}"
    proof (intro image_subsetI)
      fix i
      have e: "?f i = real ((10^i * a) mod q) / real q"
        using ratio_fraction[OF pos, of "10^i * a"] by (simp add: tail_frac_def)
      show "?f i \<in> (\<lambda>r. real r / real q) ` {..<q}"
        unfolding e by (rule imageI) (simp add: pos)
    qed
  qed simp
  have "\<not> inj ?f" using finite_range by (auto dest: finite_imageD)
  then obtain b c where ne: "b \<noteq> c" and eq: "?f b = ?f c"
    unfolding inj_def by blast
  let ?n = "min b c"
  let ?p = "max b c - ?n"
  have positive: "0 < ?p" using ne by arith
  have start: "?f (?n+?p) = ?f ?n" using eq
    by (cases "b \<le> c") (simp_all add: min_def max_def)
  have same: "?f (i+?p) = ?f i" if "?n \<le> i" for i
    using that by (induction i rule: nat_induct_at_least) (rule start, simp add: tail_shift source_digit_def)
  have "tail_period ?p ?n (source_digit ?x)"
    unfolding tail_period_def source_digit_def by (intro allI impI) (simp only: same)
  then show ?thesis by (intro exI[of _ ?n] exI[of _ ?p] conjI positive)
qed

lemma root_two_irrational: "sqrt 2 \<notin> \<rat>"
proof
  assume "sqrt 2 \<in> \<rat>"
  then obtain a b :: nat where nz: "b \<noteq> 0"
    and eq: "abs (sqrt 2) = real a / real b" and cop: "coprime a b"
    by (rule Rats_abs_nat_div_natE)
  have e: "real a = sqrt 2 * real b" using eq nz by (simp add: nonzero_eq_divide_eq)
  have "real a ^ 2 = 2 * real b ^ 2" by (simp add: e power_mult_distrib)
  then have sq: "a^2 = 2*b^2" by (subst of_nat_eq_iff[where 'a=real, symmetric]) simp
  have "even (a^2)" by (simp only: sq; simp)
  then have ea: "even a" by simp
  then obtain k where k: "a = 2*k" by (elim evenE) auto
  have b: "b^2 = 2*k^2" using sq by (simp add: k power_mult_distrib)
  have "even (b^2)" by (simp only: b; simp)
  then have eb: "even b" by simp
  have "even (gcd a b)" using ea eb by simp
  then show False using cop by simp
qed

theorem root_two_no_tail_period:
  assumes "0 < p"
  shows "\<not> tail_period p n (tail_orbit (source_digit (sqrt 2)) k)"
  using periodic_source_rational[OF tail_orbit_period_back[OF source_digit_bound] assms]
    root_two_irrational by blast

text \<open>The four source threshold bits at a decimal place are the first
four binary digits of the fractional remainder at the preceding place.\<close>

definition source_mask :: "real \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "source_mask x i n = int (threshold5_digit (source_digit (2^i*x) n))"

definition joint_mask :: "real \<Rightarrow> nat \<Rightarrow> int" where
  "joint_mask x n = 8*source_mask x 0 n + 4*source_mask x 1 n +
    2*source_mask x 2 n + source_mask x 3 n"

lemma mask_bit:
  "source_mask x i n = floor (2 * (10^n * (2^i * x))) -
     2 * floor (10^n * (2^i * x))"
proof -
  let ?y = "10^n * (2^i*x)"
  let ?t = "tail_frac (2^i*x) n"
  have bit: "floor (2*?t) = source_mask x i n"
    using source_floor[of "2^i*x" n] tail_frac_bounds[of "2^i*x" n]
    unfolding source_mask_def threshold5_digit_def
    by (cases "5 \<le> source_digit (2^i*x) n"; simp only: floor_eq_iff; simp; linarith)
  have e: "2*?t = 2*?y - of_int (2*floor ?y)"
    by (simp add: tail_frac_def frac_def algebra_simps)
  show ?thesis using bit by (simp only: e floor_diff_of_int)
qed

lemma joint_mask_floor: "joint_mask x n = floor (16 * tail_frac x n)"
proof -
  have e: "16 * tail_frac x n = 16 * (10^n*x) - of_int (16*floor (10^n*x))"
    by (simp add: tail_frac_def frac_def algebra_simps)
  show ?thesis unfolding joint_mask_def mask_bit e floor_diff_of_int
    by (simp add: power_Suc algebra_simps)
qed

theorem joint_mask_decode:
  "int (source_digit x n) =
    ceiling (((10::real)*of_int (joint_mask x n) - of_int (joint_mask x (Suc n))) / 16)"
proof -
  have a: "of_int (joint_mask x n) \<le> 16 * tail_frac x n"
    "16 * tail_frac x n < of_int (joint_mask x n) + 1"
    unfolding joint_mask_floor using floor_correct[of "16 * tail_frac x n"] by auto
  have b: "of_int (joint_mask x (Suc n)) \<le> 16 * tail_frac x (Suc n)"
    "16 * tail_frac x (Suc n) < of_int (joint_mask x (Suc n)) + 1"
    unfolding joint_mask_floor using floor_correct[of "16 * tail_frac x (Suc n)"] by auto
  let ?a = "10 * joint_mask x n - joint_mask x (Suc n)"
  let ?d = "int (source_digit x n)"
  have strict: "of_int ?a < (of_int (16 * ?d + 1)::real)"
    using a b tail_shift[of x n] by (simp; linarith)
  have small: "?a < 16 * ?d + 1" using strict by (simp only: of_int_less_iff)
  have bound: "?a \<le> 16 * ?d" using small by arith
  have real_bound: "(of_int ?a :: real) \<le> of_int (16 * ?d)" using bound by simp
  show ?thesis
    apply (rule sym, rule ceiling_unique)
    using a b tail_shift[of x n] apply (simp only: of_int_of_nat_eq; simp add: field_simps; linarith)
    using real_bound by (simp add: field_simps; linarith)
qed

theorem joint_masks_period_implies_rational:
  assumes pos: "0 < p" and rep: "\<And>i j. i < 4 \<Longrightarrow> n \<le> j \<Longrightarrow>
    source_mask x i (j+p) = source_mask x i j"
  shows "x \<in> \<rat>"
proof -
  have same: "joint_mask x (j+p) = joint_mask x j" if "n \<le> j" for j
    unfolding joint_mask_def by (simp add: rep that)
  have periodic: "tail_period p n (source_digit x)"
  proof (unfold tail_period_def, intro allI impI)
    fix j assume ge: "n \<le> j"
    have eq: "joint_mask x (Suc (j+p)) = joint_mask x (Suc j)"
      using same[of "Suc j"] ge by simp
    show "source_digit x (j+p) = source_digit x j"
      using joint_mask_decode[of x "j+p"] joint_mask_decode[of x j]
      by (simp only: same[OF ge] eq; linarith)
  qed
  show ?thesis using periodic_source_rational[OF periodic pos] .
qed

lemma mask_period_multiple:
  assumes "tail_period p n f" and "p dvd q"
  shows "tail_period q n f"
proof -
  obtain k where q: "q = p*k" using assms(2) by blast
  have "f (j+p*k) = f j" if ge: "n \<le> j" for j
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have at: "n \<le> j+p*k" using ge by simp
    have step: "f ((j+p*k)+p) = f (j+p*k)"
      using assms(1) at unfolding tail_period_def by blast
    show ?case using step Suc.IH by (simp add: algebra_simps)
  qed
  then show ?thesis unfolding tail_period_def q by blast
qed

theorem irrational_has_aperiodic_mask:
  assumes irrational: "x \<notin> \<rat>"
  shows "\<exists>i<4. \<not> (\<exists>p n. 0 < p \<and> tail_period p n (nat \<circ> source_mask x i))"
proof (rule ccontr)
  assume neg: "\<not> (\<exists>i<4. \<not> (\<exists>p n. 0 < p \<and> tail_period p n (nat \<circ> source_mask x i)))"
  have all: "\<exists>p n. 0 < p \<and> tail_period p n (nat \<circ> source_mask x i)" if "i < 4" for i
    using neg that by blast
  obtain p0 n0 where p0: "0<p0" "tail_period p0 n0 (nat \<circ> source_mask x 0)" using all[of 0] by auto
  obtain p1 n1 where p1: "0<p1" "tail_period p1 n1 (nat \<circ> source_mask x 1)" using all[of 1] by auto
  obtain p2 n2 where p2: "0<p2" "tail_period p2 n2 (nat \<circ> source_mask x 2)" using all[of 2] by auto
  obtain p3 n3 where p3: "0<p3" "tail_period p3 n3 (nat \<circ> source_mask x 3)" using all[of 3] by auto
  let ?p = "p0*p1*p2*p3"
  let ?n = "max (max n0 n1) (max n2 n3)"
  have positive: "0 < ?p" using p0 p1 p2 p3 by simp
  have d0: "p0 dvd ?p" by simp
  have d1: "p1 dvd ?p" by (simp add: mult_ac)
  have d2: "p2 dvd ?p" by (simp add: mult_ac)
  have d3: "p3 dvd ?p" by (simp add: mult_ac)
  note periods = mask_period_multiple[OF p0(2) d0] mask_period_multiple[OF p1(2) d1]
    mask_period_multiple[OF p2(2) d2] mask_period_multiple[OF p3(2) d3]
  have rep: "source_mask x i (j+?p) = source_mask x i j" if "i<4" "?n \<le> j" for i j
  proof -
    have cases: "i=0 \<or> i=1 \<or> i=2 \<or> i=3" using that by arith
    show ?thesis using periods that cases unfolding tail_period_def source_mask_def
      by (auto simp: o_def)
  qed
  show False using joint_masks_period_implies_rational[OF positive rep] irrational by contradiction
qed

text \<open>The binary-tail bound below is stated explicitly until the
infinite sum bound from binary digits has been connected to tail_frac. The
five normalized fields use the first fractional bit at weight one tenth.\<close>

lemma binary_tail_masks:
  assumes bound: "tail_frac x n < 1/9" and next_bound: "tail_frac x (Suc n) < 1/9"
  shows "source_mask x 0 n = 0" "source_mask x 1 n = 0"
    "source_mask x 2 n = 0" "source_mask x 3 n = int (source_digit x n)"
    "source_mask x 4 n = int (source_digit x n)"
proof -
  let ?t = "tail_frac x n"
  let ?d = "int (source_digit x n)"
  note b = tail_frac_bounds[of x n]
  note digit = source_floor[of x n]
  note shift = tail_shift[of x n]
  have dd: "?d = 0 \<or> ?d = 1" using bound digit b by linarith
  note next_b = tail_frac_bounds[of x "Suc n"]
  have f2: "floor (2*?t) = 0"
    using b bound by (simp only: floor_eq_iff of_int_0; linarith)
  have f4: "floor (4*?t) = 0"
    using b bound by (simp only: floor_eq_iff of_int_0; linarith)
  have f8: "floor (8*?t) = 0"
    using b bound by (simp only: floor_eq_iff of_int_0; linarith)
  have f16: "floor (16*?t) = ?d"
    using b bound next_bound next_b digit dd shift
    by (simp only: floor_eq_iff of_int_of_nat_eq; elim disjE; linarith)
  have f32: "floor (32*?t) = 3*?d"
    using b bound next_bound next_b digit dd shift
    by (simp only: floor_eq_iff of_int_mult of_int_numeral of_int_of_nat_eq; elim disjE; linarith)
  have mask: "source_mask x i n = floor (2^(Suc i)*?t) - 2*floor (2^i*?t)" for i
  proof -
    have e: "2^j*?t = 10^n*(2^j*x) - of_int ((2::int)^j*floor (10^n*x))" for j
      by (simp add: tail_frac_def frac_def algebra_simps)
    show ?thesis unfolding mask_bit
      by (simp only: e floor_diff_of_int; simp add: power_Suc algebra_simps)
  qed
  have f1: "floor ?t = 0" using b by (simp add: floor_eq_iff)
  show "source_mask x 0 n = 0" "source_mask x 1 n = 0"
    "source_mask x 2 n = 0" "source_mask x 3 n = ?d" "source_mask x 4 n = ?d"
    using mask[of 0] mask[of 1] mask[of 2] mask[of 3] mask[of 4] f2 f4 f8 f16 f32 b
    by (simp_all add: f1 f2 f4 f8 f16 f32)
qed

theorem joint_masks_no_period:
  assumes pos: "0 < p" and rep: "\<And>i j. i < 4 \<Longrightarrow> n \<le> j \<Longrightarrow>
    source_mask (sqrt 2) i (j+p) = source_mask (sqrt 2) i j"
  shows False
proof -
  have same: "joint_mask (sqrt 2) (j+p) = joint_mask (sqrt 2) j" if "n \<le> j" for j
    unfolding joint_mask_def by (simp add: rep that)
  have periodic: "tail_period p n (source_digit (sqrt 2))"
  proof (unfold tail_period_def, intro allI impI)
    fix j assume ge: "n \<le> j"
    have eq: "joint_mask (sqrt 2) (Suc (j+p)) = joint_mask (sqrt 2) (Suc j)"
      using same[of "Suc j"] ge by simp
    show "source_digit (sqrt 2) (j+p) = source_digit (sqrt 2) j"
      using joint_mask_decode[of "sqrt 2" "j+p"] joint_mask_decode[of "sqrt 2" j]
      by (simp only: same[OF ge] eq; linarith)
  qed
  show False using periodic_source_rational[OF periodic pos] root_two_irrational by blast
qed


definition undo_pass :: "bool \<Rightarrow> digit_stream \<Rightarrow> digit_stream" where
  "undo_pass r y i = (if r then y i div 2 + 5 * (y (Suc i) mod 2)
    else y (Suc i) div 2 + 5 * (y i mod 2))"

lemma undo_one:
  assumes "\<And>j. x j < 10"
  shows "undo_pass r (tail_pass r x) i = x (Suc i)"
  unfolding undo_pass_def by (rule sym, rule tail_inverse[OF assms])

theorem paired_tail_inverse:
  assumes "\<And>j. x j < 10"
  shows "undo_pass True (undo_pass False (tail_pass False (tail_pass True x))) i =
    x (Suc (Suc i))"
  using undo_one[where x=x and r=True and i="Suc i", OF assms]
  by (simp only: undo_pass_def[of True] undo_one[OF tail_pass_decimal])

lemma tail_period_forward:
  assumes "tail_period p n x"
  shows "tail_period p n (tail_pass r x)"
proof (unfold tail_period_def, intro allI impI)
  fix j assume ge: "n \<le> j"
  have a: "x (j+p) = x j" and b: "x (Suc j+p) = x (Suc j)"
    using assms ge unfolding tail_period_def by (meson le_SucI)+
  show "tail_pass r x (j+p) = tail_pass r x j"
    by (simp only: tail_pass_def a add_Suc[symmetric] b)
qed

theorem tail_period_transfer:
  assumes digits: "\<And>i. x i < 10" and "0 < p"
  shows "(\<exists>n. tail_period p n (tail_orbit x k)) \<longleftrightarrow> (\<exists>n. tail_period p n x)"
proof
  assume "\<exists>n. tail_period p n (tail_orbit x k)"
  then show "\<exists>n. tail_period p n x" using tail_orbit_period_back[where x=x, OF digits] by blast
next
  assume "\<exists>n. tail_period p n x"
  then obtain n where p: "tail_period p n x" by blast
  have "tail_period p n (tail_orbit x k)"
    by (induction k) (simp_all add: p tail_period_forward)
  then show "\<exists>n. tail_period p n (tail_orbit x k)" by blast
qed

definition canonical_open_tail :: "real \<Rightarrow> bool" where
  "canonical_open_tail x \<longleftrightarrow> 0 \<le> x \<and> (\<forall>n. 0 < tail_frac x n)"

lemma irrational_open_tail:
  assumes "0 \<le> x" "x \<notin> \<rat>"
  shows "canonical_open_tail x"
proof (unfold canonical_open_tail_def, intro conjI allI)
  show "0 \<le> x" by fact
  fix n
  show "0 < tail_frac x n"
  proof (rule ccontr)
    assume "\<not> 0 < tail_frac x n"
    then have "tail_frac x n = 0" using tail_frac_bounds[of x n] by linarith
    then have ratio: "x = of_int (floor (10^n*x)) / 10^n"
      unfolding tail_frac_def frac_def by (simp add: field_simps; linarith)
    have "x \<in> \<rat>" by (subst ratio) simp
    then show False using assms by blast
  qed
qed

theorem scaled_root_open_tail:
  "canonical_open_tail (2^i * sqrt 2)"
  "\<not> tail_period (Suc p) n (tail_orbit (source_digit (2^i * sqrt 2)) k)"
proof -
  have irr: "2^i * sqrt 2 \<notin> \<rat>"
  proof
    assume r: "2^i * sqrt 2 \<in> \<rat>"
    have "(2^i * sqrt 2) / 2^i \<in> \<rat>" by (rule Rats_divide[OF r]) simp
    then show False using root_two_irrational by simp
  qed
  show "canonical_open_tail (2^i * sqrt 2)" by (rule irrational_open_tail[OF _ irr]) simp
  show "\<not> tail_period (Suc p) n (tail_orbit (source_digit (2^i * sqrt 2)) k)"
    using periodic_source_rational[OF tail_orbit_period_back[OF source_digit_bound] zero_less_Suc]
      irr by blast
qed


text \<open>The first cell has weight one. Moving one cell towards the tail
divides its weight by ten. The boundary contributions are explicit because
the open row omits the more significant cells.\<close>

definition place :: "digit_stream \<Rightarrow> nat \<Rightarrow> real" where
  "place x n = real (x n) * (1/10)^n"

definition field_value :: "digit_stream \<Rightarrow> real" where
  "field_value x = suminf (place x)"

definition normalized_mask_field :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "normalized_mask_field x i = field_value (threshold5_digit \<circ> source_digit (2^i*x)) / 10"

lemma place_summable:
  assumes digits: "\<And>n. x n < 10"
  shows "summable (place x)"
proof (rule summable_comparison_test'[where g="\<lambda>n. 10 * (1/10::real)^n" and N=0])
  show "summable (\<lambda>n. 10 * (1/10::real)^n)" by (rule summable_mult) simp
  fix n :: nat assume "0 \<le> n"
  have "real (x n) \<le> 10" using digits[of n] by simp
  then show "norm (place x n) \<le> 10 * (1/10::real)^n"
    unfolding place_def by (simp add: mult_right_mono)
qed

lemma field_shift:
  assumes digits: "\<And>n. x n < 10"
  shows "field_value (x \<circ> Suc) = 10 * (field_value x - real (x 0))"
proof -
  have split: "(\<Sum>n. place x (Suc n)) = field_value x - real (x 0)"
    using suminf_split_head[OF place_summable[OF digits]]
    by (simp add: field_value_def place_def)
  have "(\<Sum>n. place x (Suc n)) = (\<Sum>n. (1/10) * place (x \<circ> Suc) n)"
    by (rule suminf_cong) (simp add: place_def power_Suc algebra_simps)
  also have "... = (1/10) * field_value (x \<circ> Suc)"
    unfolding field_value_def by (rule suminf_mult, rule place_summable) (simp add: digits)
  finally show ?thesis using split by (simp add: field_simps; linarith)
qed

lemma fractional_field_value:
  "field_value (source_digit x) / 10 = frac x"
proof -
  let ?r = "\<lambda>m k. source_digit x (m+k)"
  let ?d = "\<lambda>m. field_value (?r m) / 10 - tail_frac x m"
  have digits: "?r m j < 10" for m j by (rule source_digit_bound)
  have step: "?d (Suc m) = 10 * ?d m" for m
  proof -
    have row: "?r (Suc m) = ?r m \<circ> Suc" by (rule ext) simp
    show ?thesis by (subst row, subst field_shift[where x="?r m", OF digits], subst tail_shift) (simp add: field_simps)
  qed
  have scale: "?d m = 10^m * ?d 0" for m
    by (induction m) (simp, simp only: step power_Suc mult.assoc)
  have bounded: "abs (?d m) \<le> 1" for m
  proof -
    have s: "summable (place (?r m))" by (rule place_summable[OF digits])
    have nonneg: "0 \<le> field_value (?r m)" unfolding field_value_def
      by (rule suminf_nonneg[OF s]) (simp add: place_def)
    have bound: "place (?r m) j \<le> 9*(1/10::real)^j" for j
      unfolding place_def by (rule mult_right_mono) (use digits[of m j] in linarith, simp)
    have upper: "field_value (?r m) \<le> (\<Sum>j. 9*(1/10::real)^j)"
      unfolding field_value_def by (rule suminf_le[OF bound s], rule summable_mult) simp
    have "field_value (?r m) \<le> 10"
      using upper by (simp add: suminf_mult suminf_geometric)
    then show ?thesis using nonneg tail_frac_bounds[of x m] by linarith
  qed
  have zero: "abs (?d 0) = 0"
  proof (rule real_archimedian_rdiv_eq_0[where c=1])
    show "0 \<le> abs (?d 0)" by simp
    fix m :: nat assume "0 < m"
    have small: "m \<le> (10::nat)^m" by (rule less_imp_le, rule power_gt_expt) simp
    have "real m \<le> real ((10::nat)^m)" using small by simp
    then have growth: "real m \<le> (10::real)^m" by simp
    have "real m * abs (?d 0) \<le> 10^m * abs (?d 0)"
      by (rule mult_right_mono[OF growth]) simp
    also have "... = abs (?d m)" by (subst scale[of m]) (simp add: abs_mult)
    also have "... \<le> 1" by (rule bounded)
    finally show "real m * abs (?d 0) \<le> 1" .
  qed
  then show ?thesis by (simp add: tail_frac_def)
qed


lemma source_shifted_field:
  "field_value (\<lambda>k. source_digit x (n+k)) / 10 = tail_frac x n"
proof (induction n)
  case 0 then show ?case using fractional_field_value[of x] by (simp add: tail_frac_def)
next
  case (Suc n)
  let ?row = "\<lambda>k. source_digit x (n+k)"
  have row: "(\<lambda>k. source_digit x (Suc n+k)) = ?row \<circ> Suc" by (rule ext) simp
  have bound: "?row k < 10" for k by (rule source_digit_bound)
  show ?case by (subst row, subst field_shift[where x="?row", OF bound], subst tail_shift) (use Suc.IH in simp; linarith)
qed

lemma binary_source_tail_bound:
  assumes binary: "\<And>j. source_digit x j \<le> 1"
  shows "tail_frac x n \<le> 1/9"
proof -
  let ?row = "\<lambda>j. source_digit x (n+j)"
  have summable: "summable (place ?row)" by (rule place_summable) (simp add: source_digit_bound)
  have comparison: "place ?row j \<le> (1/10::real)^j" for j
  proof -
    have h: "real (?row j) \<le> 1" using binary[of "n+j"] by simp
    show ?thesis using mult_right_mono[OF h, of "(1/10::real)^j"]
      by (simp add: place_def)
  qed
  have "field_value ?row \<le> (\<Sum>j. (1/10::real)^j)"
    unfolding field_value_def by (rule suminf_le[OF comparison summable]) simp
  then show ?thesis using source_shifted_field[of x n] by (simp add: suminf_geometric; linarith)
qed

lemma irrational_binary_source_tail_strict:
  assumes binary: "\<And>j. source_digit x j \<le> 1" and irrational: "x \<notin> \<rat>"
  shows "tail_frac x n < 1/9"
proof (rule ccontr)
  assume "\<not> tail_frac x n < 1/9"
  then have eq: "tail_frac x n = 1/9" using binary_source_tail_bound[OF binary, of n] by linarith
  have expansion: "x = (of_int (floor (10^n*x)) + 1/9) / 10^n"
    using eq by (simp add: tail_frac_def frac_def field_simps; linarith)
  have "x \<in> \<rat>" by (subst expansion) simp
  then show False using irrational by contradiction
qed

theorem binary_irrational_mask_fields:
  assumes binary: "\<And>j. source_digit x j \<le> 1" and irrational: "x \<notin> \<rat>"
    and unit: "0 \<le> x" "x < 1"
  shows "normalized_mask_field x 0 = 0" "normalized_mask_field x 1 = 0"
    "normalized_mask_field x 2 = 0" "normalized_mask_field x 3 = x"
    "normalized_mask_field x 4 = x"
proof -
  have bound: "tail_frac x n < 1/9" for n
    by (rule irrational_binary_source_tail_strict[OF binary irrational])
  note masks = binary_tail_masks[OF bound bound]
  have zero0: "threshold5_digit (source_digit (2^0*x) n) = 0" for n
    using masks(1)[of n] by (simp add: source_mask_def)
  have zero1: "threshold5_digit (source_digit (2^1*x) n) = 0" for n
    using masks(2)[of n] by (simp add: source_mask_def)
  have zero2: "threshold5_digit (source_digit (2^2*x) n) = 0" for n
    using masks(3)[of n] by (simp add: source_mask_def)
  have same3: "threshold5_digit (source_digit (2^3*x) n) = source_digit x n" for n
    using masks(4)[of n] by (simp add: source_mask_def)
  have same4: "threshold5_digit (source_digit (2^4*x) n) = source_digit x n" for n
    using masks(5)[of n] by (simp add: source_mask_def)
  have fractional: "field_value (source_digit x) / 10 = x"
    using fractional_field_value[of x] unit by (simp add: frac_eq)
  have z: "place (\<lambda>_. 0) = (\<lambda>_. 0)" by (rule ext) (simp add: place_def)
  have nil: "field_value (\<lambda>_. 0) = 0" by (simp add: field_value_def z)
  show "normalized_mask_field x 0 = 0" "normalized_mask_field x 1 = 0"
    "normalized_mask_field x 2 = 0" "normalized_mask_field x 3 = x"
    "normalized_mask_field x 4 = x"
    unfolding normalized_mask_field_def
    by (simp only: o_def zero0 zero1 zero2 same3 same4 fractional nil; simp)+
qed


text \<open>The equivalence below uses an abstract target property T. For the
transcendence application T must be instantiated with the appropriate
transcendence predicate. Each aperiodic mask represents a binary irrational in the unit interval.
The target property remains a conjecture.\<close>

definition binary_irrational_unit :: "real \<Rightarrow> bool" where
  "binary_irrational_unit x \<longleftrightarrow> 0 \<le> x \<and> x < 1 \<and> x \<notin> \<rat> \<and> (\<forall>j. source_digit x j \<le> 1)"

definition binary_target_conjecture :: "(real \<Rightarrow> bool) \<Rightarrow> bool" where
  "binary_target_conjecture T \<longleftrightarrow> (\<forall>x. binary_irrational_unit x \<longrightarrow> T x)"

definition five_mask_target :: "(real \<Rightarrow> bool) \<Rightarrow> bool" where
  "five_mask_target T \<longleftrightarrow> (\<forall>x. x \<notin> \<rat> \<longrightarrow> (\<exists>i<5. T (normalized_mask_field x i)))"

lemma binary_field_decodes:
  assumes bits: "\<And>k. b k \<le> 1"
  defines "x \<equiv> field_value b / 10"
  shows "0 \<le> x" "x < 1" "source_digit x = b"
proof -
  let ?row = "\<lambda>n k. b (n+k)"
  let ?val = "\<lambda>n. field_value (?row n) / 10"
  have bound: "?row n k < 10" for n k using bits[of "n+k"] by arith
  have range: "0 \<le> ?val n \<and> ?val n < 1" for n
  proof -
    have s: "summable (place (?row n))" by (rule place_summable[OF bound])
    have lo: "0 \<le> field_value (?row n)" unfolding field_value_def
      by (rule suminf_nonneg[OF s]) (simp add: place_def)
    have comparison: "place (?row n) j \<le> (1/10::real)^j" for j
    proof -
      have h: "real (?row n j) \<le> 1" using bits[of "n+j"] by simp
      show ?thesis using mult_right_mono[OF h, of "(1/10::real)^j"] by (simp add: place_def)
    qed
    have "field_value (?row n) \<le> (\<Sum>j. (1/10::real)^j)"
      unfolding field_value_def by (rule suminf_le[OF comparison s]) simp
    then show ?thesis using lo by (simp add: suminf_geometric; linarith)
  qed
  have unit: "0 \<le> x \<and> x < 1" using range[of 0] by (simp add: x_def)
  show "0 \<le> x" "x < 1" using unit by auto
  have step: "?val (Suc n) = 10 * ?val n - real (b n)" for n
  proof -
    have row: "?row (Suc n) = ?row n \<circ> Suc" by (rule ext) simp
    show ?thesis by (subst row, subst field_shift[where x="?row n", OF bound]) (simp add: field_simps)
  qed
  have digit: "source_digit x n = b n" if "tail_frac x n = ?val n" for n
  proof -
    have "floor (10 * tail_frac x n) = int (b n)"
      using range[of "Suc n"] step[of n] that by (simp only: floor_eq_iff of_int_of_nat_eq; linarith)
    then show ?thesis unfolding source_digit_def by simp
  qed
  have aligned: "tail_frac x n = ?val n" for n
  proof (induction n)
    case 0 show ?case using unit by (simp add: tail_frac_def frac_eq x_def)
  next
    case (Suc n)
    show ?case by (simp only: tail_shift step digit[OF Suc.IH] Suc.IH)
  qed
  show "source_digit x = b" by (rule ext, rule digit[OF aligned])
qed

lemma aperiodic_mask_realization:
  assumes ap: "\<not> (\<exists>p n. 0 < p \<and> tail_period p n (nat \<circ> source_mask x i))"
  shows "binary_irrational_unit (normalized_mask_field x i)"
proof -
  let ?b = "threshold5_digit \<circ> source_digit (2^i*x)"
  let ?y = "normalized_mask_field x i"
  have bit: "?b j \<le> 1" for j by (simp add: threshold5_digit_def)
  have same: "(nat \<circ> source_mask x i) = ?b" by (rule ext) (simp add: source_mask_def)
  have lo: "0 \<le> ?y" and hi: "?y < 1" and decode: "source_digit ?y = ?b"
    unfolding normalized_mask_field_def using binary_field_decodes[where b="?b", OF bit] by auto
  have irr: "?y \<notin> \<rat>"
  proof
    assume "?y \<in> \<rat>"
    then obtain a q :: nat where nz: "q \<noteq> 0" and e: "abs ?y = real a / real q"
      and cop: "coprime a q" by (rule Rats_abs_nat_div_natE)
    have pos: "0 < q" using nz by simp
    have val: "?y = real a / real q" using lo e by simp
    obtain n p where pp: "0 < p" and rep: "tail_period p n (source_digit ?y)"
      using rational_source_cycle[OF pos, of a] by (simp only: val; blast)
    have "tail_period p n (nat \<circ> source_mask x i)" using rep by (simp only: same decode)
    then show False using pp ap by blast
  qed
  show ?thesis unfolding binary_irrational_unit_def using lo hi irr decode bit by simp
qed

theorem five_mask_target_implies_binary:
  assumes target: "five_mask_target T" and zero: "\<not> T 0"
  shows "binary_target_conjecture T"
proof (unfold binary_target_conjecture_def, intro allI impI)
  fix x assume domain: "binary_irrational_unit x"
  have binary: "source_digit x j \<le> 1" for j using domain unfolding binary_irrational_unit_def by simp
  have irrational: "x \<notin> \<rat>" and unit: "0 \<le> x" "x < 1"
    using domain unfolding binary_irrational_unit_def by auto
  obtain i where i: "i<5" "T (normalized_mask_field x i)"
    using target irrational unfolding five_mask_target_def by blast
  have cases: "i=0 \<or> i=1 \<or> i=2 \<or> i=3 \<or> i=4" using i(1) by arith
  note fields = binary_irrational_mask_fields[OF binary irrational unit]
  show "T x" using i cases fields zero by auto
qed

theorem binary_implies_five_mask_target:
  assumes binary: "binary_target_conjecture T"
  shows "five_mask_target T"
proof (unfold five_mask_target_def, intro allI impI)
  fix x :: real assume irrational: "x \<notin> \<rat>"
  obtain i where i: "i<4" "\<not> (\<exists>p n. 0<p \<and> tail_period p n (nat \<circ> source_mask x i))"
    using irrational_has_aperiodic_mask[OF irrational] by blast
  have "binary_irrational_unit (normalized_mask_field x i)"
    by (rule aperiodic_mask_realization[OF i(2)])
  then have "T (normalized_mask_field x i)" using binary unfolding binary_target_conjecture_def by blast
  then show "\<exists>i<5. T (normalized_mask_field x i)" using i(1) by (intro exI[of _ i] conjI) auto
qed

theorem five_mask_binary_equivalence:
  assumes zero: "\<not> T 0"
  shows "five_mask_target T \<longleftrightarrow> binary_target_conjecture T"
  by (rule iffI, rule five_mask_target_implies_binary[where T=T], assumption, rule zero, rule binary_implies_five_mask_target, assumption)

lemma mask_decimal: "(threshold5_digit \<circ> x) i < 10"
  by (simp add: threshold5_digit_def)

lemma field_balance:
  assumes digits: "\<And>n. d n < 10"
    and cell: "\<And>n. y n = double_reverse_first_pass_cell (a n) (d n)"
  shows "field_value y + 10 * field_value (threshold5_digit \<circ> d) =
    2 * field_value d + field_value (threshold5_digit \<circ> a)"
proof -
  have y: "y n < 10" for n by (simp add: cell double_reverse_first_pass_cell_def)
  have eq: "place y n + 10 * place (threshold5_digit \<circ> d) n =
      2 * place d n + place (threshold5_digit \<circ> a) n" for n
  proof -
    have h: "real (2*d n + threshold5_digit (a n)) = real (y n + 10 * threshold5_digit (d n))"
      by (simp only: cell tail_balance[OF digits])
    show ?thesis using arg_cong[OF h, of "\<lambda>z. z * (1/10)^n"]
      by (simp add: place_def algebra_simps)
  qed
  show ?thesis unfolding field_value_def
    by (simp only: suminf_mult[OF place_summable[OF mask_decimal], symmetric]
      suminf_mult[OF place_summable[OF digits], symmetric]
      suminf_add[OF place_summable[OF y] summable_mult[OF place_summable[OF mask_decimal]]]
      suminf_add[OF summable_mult[OF place_summable[OF digits]] place_summable[OF mask_decimal]]
      eq)
qed

theorem oriented_affine_field:
  assumes digits: "\<And>n. x n < 10"
  shows "field_value (tail_pass True x) =
      2 * field_value (x \<circ> Suc) - (99/10) * field_value (threshold5_digit \<circ> (x \<circ> Suc))
        + real (threshold5_digit (x 0))"
    and "field_value (tail_pass False (tail_pass True x)) =
      2 * field_value (tail_pass True x) - 10 * real (threshold5_digit (tail_pass True x 0))"
proof -
  have r: "field_value (tail_pass True x) + 10 * field_value (threshold5_digit \<circ> (x \<circ> Suc)) =
      2 * field_value (x \<circ> Suc) + field_value (threshold5_digit \<circ> x)"
    by (rule field_balance[where d="x \<circ> Suc" and a=x]) (simp_all add: digits tail_pass_def)
  show "field_value (tail_pass True x) =
      2 * field_value (x \<circ> Suc) - (99/10) * field_value (threshold5_digit \<circ> (x \<circ> Suc))
        + real (threshold5_digit (x 0))"
    using r field_shift[where x="threshold5_digit \<circ> x", OF mask_decimal]
    by (simp only: o_def; simp add: field_simps; linarith)
  let ?u = "tail_pass True x"
  have l: "field_value (tail_pass False ?u) + 10 * field_value (threshold5_digit \<circ> ?u) =
      2 * field_value ?u + field_value (threshold5_digit \<circ> (?u \<circ> Suc))"
    by (rule field_balance[where d="?u" and a="?u \<circ> Suc", OF tail_pass_decimal]) (simp add: tail_pass_def)
  show "field_value (tail_pass False ?u) =
      2 * field_value ?u - 10 * real (threshold5_digit (?u 0))"
    using l field_shift[where x="threshold5_digit \<circ> ?u", OF mask_decimal]
    by (simp only: o_def; simp add: field_simps; linarith)
qed


text \<open>For height certificates the first fractional threshold has weight
one hundredth. This convention differs from the first-cell normalization
of field_value. After 999 bits the scale is ten to the power 1000.\<close>

definition height_bits :: "nat \<Rightarrow> digit_stream" where
  "height_bits i = threshold5_digit \<circ> source_digit (2^i * sqrt 2)"

definition height_mask :: "nat \<Rightarrow> real" where
  "height_mask i = field_value (height_bits i) / 100"

primrec height_prefix :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "height_prefix i 0 = 0"
| "height_prefix i (Suc n) = 10 * height_prefix i n + height_bits i n"

lemma height_mask_source: "int (height_bits i n) = source_mask (sqrt 2) i n"
  by (simp add: height_bits_def source_mask_def)

lemma height_bit_limit: "height_bits i n \<le> 1"
  by (simp add: height_bits_def threshold5_digit_def)

lemma remaining_field:
  "0 \<le> field_value (\<lambda>k. height_bits i (n+k))"
  "field_value (\<lambda>k. height_bits i (n+k)) \<le> 10/9"
proof -
  let ?r = "\<lambda>k. height_bits i (n+k)"
  have s: "summable (place ?r)"
    by (rule place_summable) (simp add: height_bits_def threshold5_digit_def)
  show "0 \<le> field_value ?r" unfolding field_value_def
    by (rule suminf_nonneg[OF s]) (simp add: place_def)
  have bound: "place ?r k \<le> (1/10::real)^k" for k
  proof -
    have h: "real (?r k) \<le> 1" using height_bit_limit[of i "n+k"] by simp
    show ?thesis using mult_right_mono[OF h, of "(1/10::real)^k"]
      by (simp add: place_def)
  qed
  have "field_value ?r \<le> (\<Sum>k. (1/10::real)^k)"
    unfolding field_value_def by (rule suminf_le[OF bound s]) simp
  then show "field_value ?r \<le> 10/9" by (simp add: suminf_geometric)
qed

lemma height_mask_residual:
  "10^(Suc n) * height_mask i - real (height_prefix i n) =
    field_value (\<lambda>k. height_bits i (n+k))/10"
proof (induction n)
  case 0
  show ?case by (simp add: height_mask_def field_simps)
next
  case (Suc n)
  have digs: "height_bits i (n+k) < 10" for k using height_bit_limit[of i "n+k"] by arith
  have step: "field_value (\<lambda>k. height_bits i (Suc n+k)) =
      10 * (field_value (\<lambda>k. height_bits i (n+k)) - real (height_bits i n))"
    using field_shift[where x="\<lambda>k. height_bits i (n+k)", OF digs] by (simp add: o_def)
  show ?case using Suc.IH step
    by (simp only: power_Suc height_prefix.simps of_nat_add of_nat_mult of_nat_numeral;
        simp add: field_simps; linarith)
qed

theorem height_mask_999:
  "0 \<le> 10^1000 * height_mask i - real (height_prefix i 999)"
  "10^1000 * height_mask i - real (height_prefix i 999) \<le> 1/9"
proof -
  have show_scale: "Suc 999 = 1000" by simp
  show "0 \<le> 10^1000 * height_mask i - real (height_prefix i 999)"
    "10^1000 * height_mask i - real (height_prefix i 999) \<le> 1/9"
  using height_mask_residual[where n=999 and i=i] remaining_field[where i=i and n=999]
  by (simp only: show_scale; linarith)+

qed

ML \<open>
  val checked = @{thms five_mask_target_implies_binary binary_implies_five_mask_target five_mask_binary_equivalence binary_field_decodes aperiodic_mask_realization binary_source_tail_bound irrational_binary_source_tail_strict binary_irrational_mask_fields fractional_field_value binary_tail_masks irrational_has_aperiodic_mask height_mask_source height_mask_999
    oriented_affine_field
    paired_tail_inverse tail_period_transfer scaled_root_open_tail
    tail_pair_kernel tail_inverse tail_orbit_period_back
    source_digit_position periodic_source_rational root_two_irrational
    root_two_no_tail_period joint_mask_floor joint_mask_decode joint_masks_no_period};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted open-tail proof";
\<close>
end
