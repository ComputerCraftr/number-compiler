theory Double_Reverse_Quadratic_Y3_Upper
  imports Double_Reverse_Quadratic_Y3_Lower.Double_Reverse_Quadratic_Y3_Lower
begin
local_setup \<open>Quadratic_Endpoint.certify @{term y3_upper}
  @{thms y3_upper_def y3_lower_def y3_prefix_literal y3_int_pow999 height_pow999 witness3_K_def}
  @{binding y3_upper_square}\<close>

ML \<open>
  val checked = @{thms y3_upper_square};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
