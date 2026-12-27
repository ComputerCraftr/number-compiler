theory Radix_Ordered_Affine
  imports Main
begin

text \<open>Coefficients act on the left. The first action is applied before
the second, without a commutativity assumption on multiplication.\<close>

lemma radix_affine_then:
  fixes a b c d x :: "'a::semiring_1"
  shows "c * (a * x + b) + d = (c * a) * x + (c * b + d)"
  by (simp only: distrib_left mult.assoc add.assoc)

text \<open>Each pair is a gain and forcing for one ordered phase. The
head acts first; coefficients of the tail are therefore composed on the
left. This is an algebraic fold, not a certificate that phases came from a
particular source.\<close>

fun radix_ordered_affine_coefficients ::
  "('a::semiring_1 \<times> 'a) list \<Rightarrow> 'a \<times> 'a" where
  "radix_ordered_affine_coefficients [] = (1,0)"
| "radix_ordered_affine_coefficients ((a,b)#phases) =
    (let (gain, forcing) = radix_ordered_affine_coefficients phases
     in (gain*a, gain*b+forcing))"

lemma radix_ordered_affine_fold:
  fixes phases :: "('a::semiring_1 \<times> 'a) list"
  shows "foldl (\<lambda>x (a,b). a*x+b) start phases =
    fst (radix_ordered_affine_coefficients phases)*start +
    snd (radix_ordered_affine_coefficients phases)"
proof (induction phases arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons phase phases)
  obtain a b where phase: "phase = (a,b)" by (cases phase) auto
  obtain gain forcing where suffix: "radix_ordered_affine_coefficients phases = (gain,forcing)"
    by (cases "radix_ordered_affine_coefficients phases") auto
  show ?case using Cons.IH[of "a*start+b"]
    by (simp add: phase suffix radix_affine_then)
qed

definition radix_binary_phase_actions ::
  "(nat \<times> 'a::linordered_field) list \<Rightarrow> ('a \<times> 'a) list" where
  "radix_binary_phase_actions phases =
    map (\<lambda>p. (inverse ((2::'a)^fst p), snd p / (2::'a)^fst p)) phases"

lemma radix_binary_ordered_gain:
  fixes phases :: "(nat \<times> 'a::linordered_field) list"
  shows "fst (radix_ordered_affine_coefficients (radix_binary_phase_actions phases)) =
    inverse ((2::'a)^(sum_list (map fst phases)))"
  unfolding radix_binary_phase_actions_def
  by (induction phases) (auto simp: power_add inverse_mult_distrib mult.commute split: prod.splits)

lemma radix_affine_forcing_fixed:
  fixes gain forcing :: "'a::linordered_field"
  assumes "gain < 1"
  shows "gain*(forcing/(1-gain))+forcing = forcing/(1-gain)"
proof -
  have nonzero: "1-gain \<noteq> 0" using assms by simp
  have scaled: "(1-gain)*(forcing/(1-gain)) = forcing"
    using nonzero by simp
  show ?thesis using scaled[unfolded left_diff_distrib mult_1] by linarith
qed

lemma radix_binary_ordered_fixed_point:
  fixes phases :: "(nat \<times> 'a::linordered_field) list"
    and actions :: "('a \<times> 'a) list" and gain forcing fixed :: 'a
  defines "actions \<equiv> radix_binary_phase_actions phases"
    and "gain \<equiv> fst (radix_ordered_affine_coefficients actions)"
    and "forcing \<equiv> snd (radix_ordered_affine_coefficients actions)"
    and "fixed \<equiv> forcing/(1-gain)"
  assumes guard: "gain < 1"
  shows "foldl (\<lambda>x (a,b). a*x+b) fixed actions = fixed"
proof -
  have "gain*fixed+forcing = fixed"
    unfolding fixed_def by (rule radix_affine_forcing_fixed[OF guard])
  then show ?thesis unfolding radix_ordered_affine_fold gain_def forcing_def .
qed

lemma radix_affine_double:
  fixes a b :: "'a::semiring_1"
  shows "((\<lambda>x. a * x + b) ^^ (n+n)) =
    ((\<lambda>x. (a*a) * x + (a*b + b)) ^^ n)"
proof -
  let ?f = "\<lambda>x. a * x + b"
  have square: "(?f ^^ 2) = (\<lambda>x. (a*a) * x + (a*b + b))"
    by (rule ext) (simp only: numeral_2_eq_2 funpow.simps comp_apply id_apply radix_affine_then)
  have twice: "n+n = 2 * n" by simp
  show ?thesis by (simp only: twice funpow_mult[symmetric] square)
qed

lemma radix_nat_int_column:
  fixes total base :: nat
  assumes "0 < base"
  shows "int (total div base) = int total div int base \<and>
    int (total mod base) = int total mod int base \<and>
    0 \<le> int (total mod base) \<and> int (total mod base) < int base"
  using assms by (simp add: zdiv_int[symmetric] zmod_int[symmetric])

text \<open>Every finite contraction is a positive mixture of the issued
initial point and the fixed point. The fixed point may lie on the upper
boundary: the positive initial weight still preserves a strict upper guard.
The affine phase can be any ordered phase whose two endpoint images satisfy
the supplied interval, including a width interval with an inclusive lower
and strict upper boundary.\<close>

lemma radix_affine_finite_contraction_guard:
  fixes r start fixed a b lower upper :: "'a::linordered_field"
  assumes r_pos: "0 < r" and r_max: "r \<le> 1"
    and initial_lower: "lower \<le> a*start+b"
    and initial_upper: "a*start+b < upper"
    and fixed_lower: "lower \<le> a*fixed+b"
    and fixed_upper: "a*fixed+b \<le> upper"
  shows "lower \<le> a*(fixed+r^n*(start-fixed))+b"
    "a*(fixed+r^n*(start-fixed))+b < upper"
proof -
  let ?q = "r^n"
  let ?initial = "a*start+b"
  let ?fixed = "a*fixed+b"
  have q_pos: "0 < ?q" using r_pos by simp
  have q_max: "?q \<le> 1" by (rule power_le_one) (use r_pos r_max in auto)
  have rest: "0 \<le> 1-?q" using q_max by simp
  have low_fixed: "0 \<le> (1-?q)*(?fixed-lower)"
    by (rule mult_nonneg_nonneg) (use rest fixed_lower in auto)
  have low_initial: "0 \<le> ?q*(?initial-lower)"
    by (rule mult_nonneg_nonneg) (use q_pos initial_lower in auto)
  have high_fixed: "0 \<le> (1-?q)*(upper-?fixed)"
    by (rule mult_nonneg_nonneg) (use rest fixed_upper in auto)
  have high_initial: "0 < ?q*(upper-?initial)"
    by (rule mult_pos_pos) (use q_pos initial_upper in auto)
  have low_sum: "0 \<le> (1-?q)*(?fixed-lower) + ?q*(?initial-lower)"
    using low_fixed low_initial by linarith
  have high_sum: "0 < (1-?q)*(upper-?fixed) + ?q*(upper-?initial)"
    using high_fixed high_initial by linarith
  have low_identity: "(1-?q)*(?fixed-lower) + ?q*(?initial-lower) =
      a*(fixed+?q*(start-fixed))+b-lower"
    by (simp add: algebra_simps)
  have high_identity: "(1-?q)*(upper-?fixed) + ?q*(upper-?initial) =
      upper-(a*(fixed+?q*(start-fixed))+b)"
    by (simp add: algebra_simps)
  show "lower \<le> a*(fixed+?q*(start-fixed))+b"
    using low_sum low_identity by linarith
  show "a*(fixed+?q*(start-fixed))+b < upper"
    using high_sum high_identity by linarith
qed

lemma radix_affine_fixed_iterate:
  fixes r b start fixed :: "'a::linordered_field"
  assumes fixed: "r*fixed+b = fixed"
  shows "((\<lambda>x. r*x+b) ^^ n) start = fixed+r^n*(start-fixed)"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have step: "((\<lambda>x. r*x+b) ^^ Suc n) start =
      r*(fixed+r^n*(start-fixed))+b"
    by (simp only: funpow.simps comp_apply Suc.IH)
  show ?case using step fixed by (simp add: power_Suc algebra_simps; linarith)
qed

corollary radix_affine_iterated_phase_guard:
  fixes r b start fixed a phase lower upper :: "'a::linordered_field"
  assumes "0 < r" "r \<le> 1" "r*fixed+b = fixed"
    "lower \<le> a*start+phase" "a*start+phase < upper"
    "lower \<le> a*fixed+phase" "a*fixed+phase \<le> upper"
  shows "lower \<le> a*((\<lambda>x. r*x+b) ^^ n) start+phase"
    "a*((\<lambda>x. r*x+b) ^^ n) start+phase < upper"
  using radix_affine_finite_contraction_guard[OF assms(1,2,4,5,6,7), where n=n]
    radix_affine_fixed_iterate[OF assms(3), where n=n and start=start]
  by simp_all

lemma radix_ordered_affine_laps_guard:
  fixes actions :: "('a::linordered_field \<times> 'a) list"
    and start fixed a phase lower upper gain forcing :: 'a
  defines "gain \<equiv> fst (radix_ordered_affine_coefficients actions)"
    and "forcing \<equiv> snd (radix_ordered_affine_coefficients actions)"
  assumes gain_pos: "0 < gain" and gain_max: "gain \<le> 1"
    and fixed: "gain*fixed+forcing = fixed"
    and initial_lower: "lower \<le> a*start+phase"
    and initial_upper: "a*start+phase < upper"
    and fixed_lower: "lower \<le> a*fixed+phase"
    and fixed_upper: "a*fixed+phase \<le> upper"
  shows "lower \<le> a*((\<lambda>x. foldl (\<lambda>y (g,f). g*y+f) x actions) ^^ n) start+phase"
    "a*((\<lambda>x. foldl (\<lambda>y (g,f). g*y+f) x actions) ^^ n) start+phase < upper"
proof -
  have lap: "(\<lambda>x. foldl (\<lambda>y (g,f). g*y+f) x actions) =
      (\<lambda>x. gain*x+forcing)"
    by (rule ext) (simp only: radix_ordered_affine_fold gain_def forcing_def)
  show "lower \<le> a*((\<lambda>x. foldl (\<lambda>y (g,f). g*y+f) x actions) ^^ n) start+phase"
    "a*((\<lambda>x. foldl (\<lambda>y (g,f). g*y+f) x actions) ^^ n) start+phase < upper"
    unfolding lap
    by (rule radix_affine_iterated_phase_guard[OF gain_pos gain_max fixed
        initial_lower initial_upper fixed_lower fixed_upper])+
qed

lemma radix_affine_fixed_boundary_strict:
  fixes r start fixed a b upper :: "'a::linordered_field"
  assumes "0 < r" "a*start+b < upper" "a*fixed+b = upper"
  shows "a*(fixed+r^n*(start-fixed))+b < upper"
proof -
  have positive: "0 < r^n*(upper-(a*start+b))"
    by (rule mult_pos_pos) (use assms in auto)
  have exact: "upper-(a*(fixed+r^n*(start-fixed))+b) =
      r^n*(upper-(a*start+b))"
    unfolding assms(3)[symmetric] by (simp add: algebra_simps)
  show ?thesis using positive exact by linarith
qed

ML \<open>
  val checked = @{thms radix_affine_then radix_ordered_affine_fold
    radix_binary_ordered_gain radix_affine_forcing_fixed radix_binary_ordered_fixed_point
    radix_affine_double radix_nat_int_column
    radix_affine_finite_contraction_guard radix_affine_fixed_iterate
    radix_affine_iterated_phase_guard radix_ordered_affine_laps_guard
    radix_affine_fixed_boundary_strict};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted ordered affine contract";
\<close>

end
