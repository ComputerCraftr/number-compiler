theory Double_Reverse_Quadratic_Y3_Lower
  imports Double_Reverse_Quadratic_Y3_Error.Double_Reverse_Quadratic_Y3_Error
    Double_Reverse_Quadratic_Endpoint_Tools.Double_Reverse_Quadratic_Endpoint_Tools
begin
local_setup \<open>Quadratic_Endpoint.certify @{term y3_lower}
  @{thms y3_lower_def y3_lower_def y3_prefix_literal y3_int_pow999 height_pow999 witness3_K_def}
  @{binding y3_lower_square}\<close>

ML \<open>
  val checked = @{thms y3_lower_square};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
