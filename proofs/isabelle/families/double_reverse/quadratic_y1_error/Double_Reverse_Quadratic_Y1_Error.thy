theory Double_Reverse_Quadratic_Y1_Error
  imports Double_Reverse_Quadratic_Y1_Prefix.Double_Reverse_Quadratic_Y1_Prefix
    Double_Reverse_Quadratic_Scaled_Hull.Double_Reverse_Quadratic_Scaled_Hull
begin

text \<open>The endpoints enclose the actual full output at scale 10^1000.
The upper endpoint preserves the coupled hull's exact additive error.\<close>

definition y1_lower :: int where y1_lower_alias:
  "y1_lower = quadratic_output_lower 80 y1_prefix_k witness1_K"
lemmas y1_lower_def = y1_lower_alias[unfolded quadratic_output_lower_def]
definition y1_upper :: int where "y1_upper = y1_lower+18"

lemmas y1_int_pow999 = quadratic_int_pow999

text \<open>Publish the checked endpoint numeral at its source, so both
endpoint squares and the downstream quotient consume the same theorem.\<close>

local_setup \<open>fn lthy =>
 let
  val ctxt = Local_Theory.target_of lthy
  val rules = @{thms y1_lower_def y1_prefix_literal quadratic_int_pow999 height_pow999 witness1_K_literal}
  val ss = fold Simplifier.add_simp rules (put_simpset HOL_basic_ss ctxt)
  val expanded = Simplifier.rewrite ss (Thm.cterm_of ctxt @{term y1_lower})
  val result = Thm.transitive expanded (Simplifier.rewrite ctxt (Thm.rhs_of expanded))
  val _ = HOLogic.dest_number (Thm.term_of (Thm.rhs_of result))
  val fact = result RS @{thm meta_eq_to_obj_eq}
  val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
    then () else error "Untrusted Y1 endpoint"
 in snd (Local_Theory.note ((@{binding y1_lower_literal}, []), [fact]) lthy) end\<close>

lemma y1_endpoint_order: "0 < y1_lower \<and> y1_lower < y1_upper"
proof -
  have positive: "0 < y1_lower"
    by (simp only: y1_lower_literal; simp)
  show ?thesis using positive by (simp add: y1_upper_def)
qed

lemma y1_output_enclosure:
  "of_int y1_lower \<le> (10::real)^1000*quadratic_seed_output 1 0 2"
  "(10::real)^1000*quadratic_seed_output 1 0 2 \<le> of_int y1_upper"
proof -
  have factor: "10*(8) = (of_int (80::int)::real)" by (simp add: field_simps)
  note hull = quadratic_integer_output_enclosure[OF y1_output_prefix factor]
  show "of_int y1_lower \<le> (10::real)^1000*quadratic_seed_output 1 0 2"
    "(10::real)^1000*quadratic_seed_output 1 0 2 \<le> of_int y1_upper"
    using hull by (simp_all only: y1_lower_alias y1_upper_def quadratic_output_upper_def)
qed

ML \<open>
  val checked = @{thms y1_lower_literal y1_endpoint_order y1_output_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted coupled endpoint";
\<close>
end
