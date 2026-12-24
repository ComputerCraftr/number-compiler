theory Double_Reverse_Quadratic_Y1_Upper
  imports Double_Reverse_Quadratic_Y1_Lower.Double_Reverse_Quadratic_Y1_Lower
begin
local_setup \<open>Quadratic_Endpoint.certify @{term y1_upper}
  @{thms y1_upper_def y1_lower_def y1_prefix_literal y1_int_pow999 height_pow999 witness1_K_def}
  @{binding y1_upper_square}\<close>

ML \<open>
  val checked = @{thms y1_upper_square};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
