theory Double_Reverse_Quadratic_Y1_Threshold
  imports Double_Reverse_Quadratic_Y1_GramCross.Double_Reverse_Quadratic_Y1_GramCross
begin

definition y1_delta2 :: int where "y1_delta2 = y1_g00*y1_g11-y1_g01*y1_g01"
definition y1_minor_limit :: int where "y1_minor_limit = 10^1333"

lemma y1_first_minor: "6*10^664 \<le> y1_g00"
  by (simp only: y1_g00_literal; simp)
local_setup \<open>fn lthy =>
 let val th = Height_Decimal.power (Local_Theory.target_of lthy) 664
 in snd (Local_Theory.note ((@{binding y1_nat_pow664}, []), [th]) lthy) end\<close>
lemmas y1_int_pow664 =
  arg_cong[OF y1_nat_pow664, of int, unfolded of_nat_power of_nat_numeral]
local_setup \<open>fn lthy =>
 let
  val ctxt = Local_Theory.target_of lthy
  val ss = Simplifier.add_simp @{thm y1_int_pow664} (put_simpset HOL_basic_ss ctxt)
  val expanded = Simplifier.rewrite ss (Thm.cterm_of ctxt @{term "(6::int)*10^664"})
  val evaluated = Simplifier.rewrite ctxt (Thm.rhs_of expanded)
  val literal = Thm.transitive expanded evaluated RS @{thm meta_eq_to_obj_eq}
 in snd (Local_Theory.note ((@{binding y1_threshold_literal}, []), [literal]) lthy) end\<close>
local_setup \<open>Quadratic_Gram_Product.certify @{term "(6::int)*10^664"} @{term y1_g00}
  @{thm y1_threshold_literal} @{thm y1_g00_literal} @{binding y1_threshold_product}\<close>
lemma y1_second_minor: "6*10^664*y1_g00 \<le> y1_delta2"
  by (simp only: y1_delta2_def y1_diag_product y1_cross_square y1_threshold_product; simp)

ML \<open>
  val checked = @{thms y1_first_minor y1_nat_pow664 y1_int_pow664 y1_threshold_literal y1_second_minor y1_delta2_def y1_minor_limit_def y1_threshold_product};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
