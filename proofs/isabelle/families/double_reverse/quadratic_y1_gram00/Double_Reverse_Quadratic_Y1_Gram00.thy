theory Double_Reverse_Quadratic_Y1_Gram00
  imports Double_Reverse_Quadratic_Y1_Row1.Double_Reverse_Quadratic_Y1_Row1 Double_Reverse_Height_Dot.Double_Reverse_Height_Dot
begin
local_setup \<open>Height_Dot.certify @{term y1_g00} @{thm y1_g00_def}
  @{thms y1_u00_def y1_u01_def y1_u02_def y1_row_0_literal} @{thms y1_u00_def y1_u01_def y1_u02_def y1_row_0_literal} @{binding y1_g00_literal}\<close>

ML \<open>
  val checked = @{thms y1_g00_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
