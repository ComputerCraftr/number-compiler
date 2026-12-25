theory Double_Reverse_Quadratic_Y1_Gram11
  imports Double_Reverse_Quadratic_Y1_Gram01.Double_Reverse_Quadratic_Y1_Gram01
begin
local_setup \<open>Height_Dot.certify @{term y1_g11} @{thm y1_g11_def}
  @{thms y1_u10_def y1_u11_def y1_u12_def y1_row_1_literal} @{thms y1_u10_def y1_u11_def y1_u12_def y1_row_1_literal} @{binding y1_g11_literal}\<close>

ML \<open>
  val checked = @{thms y1_g11_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
