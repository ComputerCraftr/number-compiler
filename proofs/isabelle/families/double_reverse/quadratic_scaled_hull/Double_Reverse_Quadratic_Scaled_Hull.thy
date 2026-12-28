theory Double_Reverse_Quadratic_Scaled_Hull
  imports Double_Reverse_Quadratic_Prefix.Double_Reverse_Quadratic_Prefix
begin

text \<open>One integer endpoint owner for the coupled 999-digit output hull.
The integer inputs remain supplied by each source and mask certificate.\<close>

definition quadratic_output_lower :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where
  "quadratic_output_lower a k m = a*10^999+40*int k-198*m"

definition quadratic_output_upper :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where
  "quadratic_output_upper a k m = quadratic_output_lower a k m+18"

lemma quadratic_int_pow999: "(10::int)^999 = int ((10::nat)^999)"
  by (simp only: of_nat_power of_nat_numeral)

text \<open>Publish a source-derived endpoint numeral once for its checked
square and later consumers. The supplied rules carry the source authority.\<close>

ML \<open>
structure Quadratic_Hull_Numeral =
struct
fun publish target definitions binding lthy =
 let
  val ctxt = Local_Theory.target_of lthy
  val ss = fold Simplifier.add_simp definitions (put_simpset HOL_basic_ss ctxt)
  val expanded = Simplifier.rewrite ss (Thm.cterm_of ctxt target)
  val result = Thm.transitive expanded (Simplifier.rewrite ctxt (Thm.rhs_of expanded))
  val _ = HOLogic.dest_number (Thm.term_of (Thm.rhs_of result))
  val fact = result RS @{thm meta_eq_to_obj_eq}
  val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
    then () else error "Untrusted source-derived hull endpoint"
 in snd (Local_Theory.note ((binding, []), [fact]) lthy) end
end
\<close>

lemma scaled_prefix_hull:
  fixes f c a k m y :: real
  assumes lo: "c+(20*k-99*m)/(5*f) \<le> y"
    and hi: "y \<le> c+(20*k-99*m+9)/(5*f)"
    and fp: "0 < f" and factor: "10*c=a"
  shows "a*f+40*k-198*m \<le> 10*f*y"
    and "10*f*y \<le> a*f+40*k-198*m+18"
proof -
  have pos: "0 < 5*f" using fp by simp
  have l: "20*k-99*m \<le> (y-c)*(5*f)"
    using lo by (simp only: pos_divide_le_eq[OF pos, symmetric]; linarith)
  have h: "(y-c)*(5*f) \<le> 20*k-99*m+9"
    using hi by (simp only: pos_le_divide_eq[OF pos, symmetric]; linarith)
  show "a*f+40*k-198*m \<le> 10*f*y"
    using l unfolding factor[symmetric] by (simp only: algebra_simps; linarith)
  show "10*f*y \<le> a*f+40*k-198*m+18"
    using h unfolding factor[symmetric] by (simp only: algebra_simps; linarith)
qed

lemma decimal_hull_scale: "(10::real)^1000 = 10*10^999"
proof -
  have index: "(1000::nat) = Suc 999" by simp
  show ?thesis by (subst index, rule power_Suc)
qed

lemma quadratic_integer_output_enclosure:
  fixes c y :: real and a m :: int and k :: nat
  assumes lo: "c+(20*real k-99*of_int m)/(5*10^999) \<le> y"
    and hi: "y \<le> c+(20*real k-99*of_int m+9)/(5*10^999)"
    and factor: "10*c=of_int a"
  shows "of_int (quadratic_output_lower a k m) \<le> (10::real)^1000*y"
    "(10::real)^1000*y \<le> of_int (quadratic_output_upper a k m)"
proof -
  have fp: "0 < (10::real)^999" by (rule zero_less_power) simp
  note hull = scaled_prefix_hull[OF lo hi fp factor]
  show "of_int (quadratic_output_lower a k m) \<le> (10::real)^1000*y"
    "(10::real)^1000*y \<le> of_int (quadratic_output_upper a k m)"
    using hull by (simp_all only: decimal_hull_scale quadratic_output_upper_def
        quadratic_output_lower_def of_int_add of_int_diff of_int_mult of_int_power
        of_int_numeral of_int_of_nat_eq)
qed

ML \<open>
  val checked = @{thms quadratic_output_lower_def quadratic_output_upper_def
    quadratic_int_pow999 scaled_prefix_hull decimal_hull_scale quadratic_integer_output_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted scaled quadratic output hull";
\<close>
end
