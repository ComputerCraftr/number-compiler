theory Double_Reverse_Quadratic_Y1_Row0
  imports Double_Reverse_Quadratic_Y1_Inputs.Double_Reverse_Quadratic_Y1_Inputs
begin
local_setup \<open>Height_Row.certify @{term y1_w0}
  @{thms y1_w0_def} @{thms y1_u00_def y1_u01_def y1_u02_def}
  @{thms y1_F_literal y1_S_literal y1_K_literal} @{binding y1_row_0_literal}\<close>

ML \<open>
  val checked = @{thms y1_row_0_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
