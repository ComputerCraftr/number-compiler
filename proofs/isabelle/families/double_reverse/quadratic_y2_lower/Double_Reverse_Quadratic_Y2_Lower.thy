theory Double_Reverse_Quadratic_Y2_Lower
  imports Double_Reverse_Quadratic_Y2_Error.Double_Reverse_Quadratic_Y2_Error
    Double_Reverse_Quadratic_Endpoint_Tools.Double_Reverse_Quadratic_Endpoint_Tools
begin
local_setup \<open>Quadratic_Endpoint.certify @{term y2_lower}
  @{thms y2_lower_def y2_lower_def y2_prefix_literal y2_int_pow999 height_pow999 witness2_K_def}
  @{binding y2_lower_square}\<close>

ML \<open>
  val checked = @{thms y2_lower_square};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
