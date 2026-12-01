theory Antihydra_Physical_Cylinder
  imports Antihydra_Physical_Clock Antihydra_Arithmetic_Cylinder_Lift
begin

text \<open>The accumulator is the scaled clock polynomial on a dyadic source
cylinder. The quotient is supplied at application time. At an intermediate
cut the local slope is the gain already accumulated times the remaining
power of two, so halving the slope is exact before the last tick.\<close>

record ah_clock_polynomial =
  ah_clock_quadratic :: int
  ah_clock_linear :: int
  ah_clock_ledger :: int
  ah_clock_constant :: int

definition ah_clock_zero :: ah_clock_polynomial where
  "ah_clock_zero = \<lparr>ah_clock_quadratic=0, ah_clock_linear=0,
    ah_clock_ledger=0, ah_clock_constant=0\<rparr>"

definition ah_clock_eval :: "ah_clock_polynomial \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "ah_clock_eval coeff u a = ah_clock_quadratic coeff * u^2 +
    ah_clock_linear coeff * u + ah_clock_ledger coeff * a + ah_clock_constant coeff"

definition ah_scaled_return :: "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "ah_scaled_return is_odd h a =
    (if is_odd then 3*h^2-6*h-25 else 3*h^2+8*a-4)"

definition ah_clock_add ::
  "bool \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> ah_clock_polynomial \<Rightarrow> ah_clock_polynomial" where
  "ah_clock_add is_odd q slope delta coeff =
    \<lparr>ah_clock_quadratic = ah_clock_quadratic coeff + 3*slope^2,
     ah_clock_linear = ah_clock_linear coeff + 6*slope*(q-(if is_odd then 1 else 0)),
     ah_clock_ledger = ah_clock_ledger coeff + (if is_odd then 0 else 8),
     ah_clock_constant = ah_clock_constant coeff +
       ah_scaled_return is_odd q delta\<rparr>"

lemma ah_clock_add_eval:
  "ah_clock_eval (ah_clock_add is_odd q slope delta coeff) u a =
    ah_clock_eval coeff u a + ah_scaled_return is_odd (q+slope*u) (a+delta)"
  unfolding ah_clock_eval_def ah_clock_add_def ah_scaled_return_def
  by (cases is_odd; simp add: power2_eq_square algebra_simps)

fun ah_clock_fold ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> ah_clock_polynomial \<Rightarrow> ah_clock_polynomial" where
  "ah_clock_fold 0 gain r delta coeff = coeff"
| "ah_clock_fold (Suc n) gain r delta coeff =
    ah_clock_fold n (3*gain) (antihydra_family_step r)
      (delta + (2-3*int (r mod 2)))
      (ah_clock_add (odd r) (int r) (int (2^(Suc n)*gain)) delta coeff)"

lemma ah_clock_slope_advance:
  "(3 * ((2::nat)^Suc n * gain)) div 2 = 2^n * (3*gain)"
proof -
  have "3 * ((2::nat)^Suc n * gain) = 2 * (2^n * (3*gain))"
    by (simp add: power_Suc algebra_simps)
  then show ?thesis by simp
qed

lemma ah_scaled_return_is_literal:
  assumes large: "8 \<le> H" and live: "0 \<le> a"
  shows "ah_scaled_return (odd H) (int H) a =
    4 * int (word_ticks (continuing_section_word (nat a) (H-4)))"
proof (cases "even H")
  case True
  have "\<exists>k. H = 2*k+4 \<and> 2 \<le> k" using large True by presburger
  then obtain k where width: "H = 2*k+4" and k: "2 \<le> k" by blast
  have word: "continuing_section_word (nat a) (H-4) = even_macro_word (nat a) k"
    by (simp add: width continuing_section_word_def)
  have clock: "4 * int (word_ticks (even_macro_word (nat a) k)) =
    3 * (int H)^2 + 8*a - 4"
    using antihydra_even_return_roof[OF k, of "nat a"] live width by simp
  show ?thesis using clock True word by (simp add: ah_scaled_return_def)
next
  case False
  have "\<exists>k. H = 2*k+5 \<and> 1 \<le> k" using large False by presburger
  then obtain k where width: "H = 2*k+5" and k: "1 \<le> k" by blast
  have word: "continuing_section_word (nat a) (H-4) = odd_macro_word k"
    by (simp add: width continuing_section_word_def)
  have clock: "4 * int (word_ticks (odd_macro_word k)) =
    3 * (int H)^2 - 6*int H - 25"
    using antihydra_odd_return_roof[OF k] width by simp
  show ?thesis using clock False word by (simp add: ah_scaled_return_def)
qed

theorem ah_clock_fold_exact:
  assumes large: "8 \<le> r+2^n*gain*u"
    and safe: "antihydra_block_safe (r+2^n*gain*u) (a+delta) n"
  shows "ah_clock_eval (ah_clock_fold n gain r delta coeff) (int u) a =
    ah_clock_eval coeff (int u) a +
      4 * int (literal_return_time (r+2^n*gain*u) (a+delta) n)"
  using assms
proof (induction n arbitrary: r gain delta coeff)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?s = "(2::nat)^n*gain*u"
  let ?slope = "(2::nat)^Suc n*gain"
  let ?h = "r+?slope*u"
  let ?change = "2-3*int (r mod 2)"
  let ?coeff = "ah_clock_add (odd r) (int r) (int ?slope) delta coeff"
  have h: "?h = r+2*?s" by (simp add: power_Suc algebra_simps)
  have parity: "?h mod 2 = r mod 2" by (simp only: h; simp)
  have odd: "odd ?h = odd r" by (simp only: odd_iff_mod_2_eq_one parity)
  have advance: "antihydra_family_step ?h = antihydra_family_step r+2^n*(3*gain)*u"
    unfolding h using antihydra_family_step_even_translation[of r ?s]
    by (simp add: algebra_simps)
  have monotone: "?h \<le> antihydra_family_step ?h"
    by (simp add: antihydra_family_step_def)
  have "8 \<le> antihydra_family_step ?h" using Suc.prems(1) monotone by (rule le_trans)
  then have next_large: "8 \<le> antihydra_family_step r+2^n*(3*gain)*u"
    unfolding advance .
  have live: "0 \<le> a+delta"
    and next_safe: "antihydra_block_safe (antihydra_family_step r+2^n*(3*gain)*u)
      (a+(delta+?change)) n"
    using Suc.prems(2) unfolding antihydra_block_safe_Suc
    by (simp_all only: parity advance add.assoc)
  have clock: "ah_clock_eval ?coeff (int u) a =
    ah_clock_eval coeff (int u) a +
      4 * int (word_ticks (continuing_section_word (nat (a+delta)) (?h-4)))"
    using ah_clock_add_eval[of "odd r" "int r" "int ?slope" delta coeff "int u" a]
      ah_scaled_return_is_literal[OF Suc.prems(1) live]
    by (simp only: odd of_nat_add of_nat_mult)
  have rest: "ah_clock_eval (ah_clock_fold n (3*gain) (antihydra_family_step r)
      (delta+?change) ?coeff) (int u) a =
      ah_clock_eval ?coeff (int u) a +
        4 * int (literal_return_time (antihydra_family_step ?h) (a+delta+?change) n)"
    using Suc.IH[OF next_large next_safe, of ?coeff]
    by (simp only: advance add.assoc)
  show ?case by (simp only: ah_clock_fold.simps(2) literal_return_time.simps(2)
      rest clock parity of_nat_add distrib_left add.assoc)
qed

corollary antihydra_quotient_clock_exact:
  assumes large: "8 \<le> H" and safe: "antihydra_block_safe H a n"
  shows "ah_clock_eval (ah_clock_fold n 1 (H mod 2^n) 0 ah_clock_zero)
      (int (H div 2^n)) a = 4 * int (literal_return_time H a n)"
proof -
  have quotient: "H mod 2^n + 2^n*1*(H div 2^n) = H"
    using div_mult_mod_eq[of H "2^n"] by (simp add: algebra_simps)
  have "8 \<le> H mod 2^n + 2^n*1*(H div 2^n)"
    using large unfolding quotient .
  moreover have "antihydra_block_safe (H mod 2^n + 2^n*1*(H div 2^n)) (a+0) n"
    using safe unfolding quotient by simp
  ultimately show ?thesis
    using ah_clock_fold_exact[of "H mod 2^n" n 1 "H div 2^n" a 0 ah_clock_zero]
    by (simp add: quotient ah_clock_zero_def ah_clock_eval_def)
qed

ML \<open>
  val checked = @{thms ah_clock_add_eval ah_clock_slope_advance ah_scaled_return_is_literal
    ah_clock_fold_exact antihydra_quotient_clock_exact};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra quotient clock proof depends on an untrusted proof";
\<close>

end
