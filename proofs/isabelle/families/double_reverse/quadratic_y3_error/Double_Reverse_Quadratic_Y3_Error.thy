theory Double_Reverse_Quadratic_Y3_Error
  imports Double_Reverse_Quadratic_Y3_Prefix.Double_Reverse_Quadratic_Y3_Prefix
    Double_Reverse_Quadratic_Scaled_Hull.Double_Reverse_Quadratic_Scaled_Hull
begin

text \<open>The endpoints enclose the actual full output at scale 10^1000.
The upper endpoint preserves the coupled hull's exact additive error.\<close>

definition y3_lower :: int where y3_lower_alias:
  "y3_lower = quadratic_output_lower 440 y3_prefix_k witness3_K"
lemmas y3_lower_def = y3_lower_alias[unfolded quadratic_output_lower_def]
definition y3_upper :: int where "y3_upper = y3_lower+18"

lemmas y3_int_pow999 = quadratic_int_pow999

local_setup \<open>Quadratic_Hull_Numeral.publish @{term y3_lower}
  @{thms y3_lower_def y3_prefix_literal quadratic_int_pow999 height_pow999 witness3_K_literal}
  @{binding y3_lower_literal}\<close>

lemma y3_endpoint_order: "0 < y3_lower \<and> y3_lower < y3_upper"
proof -
  have positive: "0 < y3_lower"
    by (simp only: y3_lower_literal; simp)
  show ?thesis using positive by (simp add: y3_upper_def)
qed

lemma y3_output_enclosure:
  "of_int y3_lower \<le> (10::real)^1000*quadratic_seed_output 3 1 1"
  "(10::real)^1000*quadratic_seed_output 3 1 1 \<le> of_int y3_upper"
proof -
  have factor: "10*(44) = (of_int (440::int)::real)" by (simp add: field_simps)
  note hull = quadratic_integer_output_enclosure[OF y3_output_prefix factor]
  show "of_int y3_lower \<le> (10::real)^1000*quadratic_seed_output 3 1 1"
    "(10::real)^1000*quadratic_seed_output 3 1 1 \<le> of_int y3_upper"
    using hull by (simp_all only: y3_lower_alias y3_upper_def quadratic_output_upper_def)
qed

ML \<open>
  val checked = @{thms y3_lower_literal y3_endpoint_order y3_output_enclosure};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted coupled endpoint";
\<close>
end
