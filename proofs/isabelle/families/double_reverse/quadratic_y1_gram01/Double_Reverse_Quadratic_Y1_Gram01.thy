theory Double_Reverse_Quadratic_Y1_Gram01
  imports Double_Reverse_Quadratic_Y1_Gram00.Double_Reverse_Quadratic_Y1_Gram00
begin
local_setup \<open>Height_Dot.certify @{term y1_g01} @{thm y1_g01_def}
  @{thms y1_u00_def y1_u01_def y1_u02_def y1_row_0_literal} @{thms y1_u10_def y1_u11_def y1_u12_def y1_row_1_literal} @{binding y1_g01_literal}\<close>

ML \<open>
  val checked = @{thms y1_g01_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
