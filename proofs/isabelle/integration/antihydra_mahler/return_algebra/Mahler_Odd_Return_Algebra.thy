theory Mahler_Odd_Return_Algebra
  imports "HOL.Rat"
begin

text \<open>These rational and polynomial laws concern an already admitted
odd return. They do not issue an integer source or a compatible real tail.\<close>

lemma odd_return_chart_equivalence:
  fixes f :: rat
  assumes pos: "0 < a" "0 < b"
  shows "(1/3 + a/(3*b) \<le> f \<and> f < 1/3 + a/(2*b)) =
    (1/3 \<le> (b/a)*(f - 1/3) \<and> (b/a)*(f - 1/3) < 1/2)"
  using pos
  by (simp add: field_simps; linarith)

lemma odd_return_fixed_point:
  fixes f gain innovation denominator :: rat
  assumes "gain \<noteq> denominator" "denominator \<noteq> 0"
  shows "((gain*f - innovation) / denominator = f) =
    (f = innovation / (gain-denominator))"
  using assms by (simp add: field_simps; linarith)

lemma odd_return_conjugacy:
  fixes source endpoint gain forcing denominator :: rat
  assumes "denominator \<noteq> 0" "gain = 3*forcing"
    "endpoint = (gain*source + forcing)/denominator"
  shows "-3*endpoint-1 = (gain/denominator)*(-3*source-1)-1"
  using assms by (simp add: field_simps; linarith)

fun odd_return_polynomial :: "nat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int" where
  "odd_return_polynomial 0 x scale p = p"
| "odd_return_polynomial (Suc n) x scale p =
    x * odd_return_polynomial n x scale p + (if n=0 then scale else 0)"

lemma odd_return_polynomial_closed:
  assumes "0 < q"
  shows "odd_return_polynomial q x scale p = x^q * p + scale*x^(q-1)"
  using assms
proof (induction q)
  case 0
  then show ?case by simp
next
  case (Suc q)
  show ?case
  proof (cases "q=0")
    case True
    then show ?thesis by simp
  next
    case False
    have succ: "q = Suc (q - 1)" using False by simp
    have power: "x*x^(q-1) = (x::int)^q"
      by (subst succ) (simp add: power_Suc mult.commute)
    have "odd_return_polynomial q x scale p = x^q*p + scale*x^(q-1)"
      using Suc.IH False by simp
    then show ?thesis using False power
      by (simp add: power_Suc algebra_simps)
  qed
qed

ML \<open>
  val checked = @{thms odd_return_chart_equivalence odd_return_fixed_point
    odd_return_polynomial_closed odd_return_conjugacy};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Mahler odd return algebra has an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
