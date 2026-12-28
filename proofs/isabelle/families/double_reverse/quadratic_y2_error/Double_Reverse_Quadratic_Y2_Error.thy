theory Double_Reverse_Quadratic_Y2_Error
  imports Double_Reverse_Quadratic_Y2_Prefix.Double_Reverse_Quadratic_Y2_Prefix
    Double_Reverse_Quadratic_Scaled_Hull.Double_Reverse_Quadratic_Scaled_Hull
begin

text \<open>The endpoints enclose the actual full output at scale 10^1000.
The upper endpoint preserves the coupled hull's exact additive error.\<close>

definition y2_lower :: int where y2_lower_alias:
  "y2_lower = quadratic_output_lower 2 y2_prefix_k witness2_K"
lemmas y2_lower_def = y2_lower_alias[unfolded quadratic_output_lower_def]
definition y2_upper :: int where "y2_upper = y2_lower+18"

lemmas y2_int_pow999 = quadratic_int_pow999

local_setup \<open>Quadratic_Hull_Numeral.publish @{term y2_lower}
  @{thms y2_lower_def y2_prefix_literal quadratic_int_pow999 height_pow999 witness2_K_literal}
  @{binding y2_lower_literal}\<close>

lemma y2_endpoint_order: "0 < y2_lower \<and> y2_lower < y2_upper"
proof -
  have positive: "0 < y2_lower"
    by (simp only: y2_lower_literal; simp)
  show ?thesis using positive by (simp add: y2_upper_def)
qed

lemma y2_output_enclosure:
  "of_int y2_lower \<le> (10::real)^1000*quadratic_seed_output 2 0 5"
  "(10::real)^1000*quadratic_seed_output 2 0 5 \<le> of_int y2_upper"
proof -
  have factor: "10*(1/5) = (of_int (2::int)::real)" by (simp add: field_simps)
  note hull = quadratic_integer_output_enclosure[OF y2_output_prefix factor]
  show "of_int y2_lower \<le> (10::real)^1000*quadratic_seed_output 2 0 5"
    "(10::real)^1000*quadratic_seed_output 2 0 5 \<le> of_int y2_upper"
    using hull by (simp_all only: y2_lower_alias y2_upper_def quadratic_output_upper_def)
qed

ML \<open>
  val checked = @{thms y2_lower_literal y2_endpoint_order y2_output_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted coupled endpoint";
\<close>
end
