theory Double_Reverse_Quadratic_Y1_Row1
  imports Double_Reverse_Quadratic_Y1_Row0.Double_Reverse_Quadratic_Y1_Row0
begin
local_setup \<open>Height_Row.certify @{term y1_w1}
  @{thms y1_w1_def} @{thms y1_u10_def y1_u11_def y1_u12_def}
  @{thms y1_F_literal y1_S_literal y1_K_literal} @{binding y1_row_1_literal}\<close>

ML \<open>
  val checked = @{thms y1_row_1_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
