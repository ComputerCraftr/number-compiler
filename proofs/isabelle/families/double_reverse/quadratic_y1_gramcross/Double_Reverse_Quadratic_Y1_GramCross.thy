theory Double_Reverse_Quadratic_Y1_GramCross
  imports Double_Reverse_Quadratic_Y1_Diag.Double_Reverse_Quadratic_Y1_Diag Double_Reverse_Quadratic_Gram_Product.Double_Reverse_Quadratic_Gram_Product
begin
local_setup \<open>Quadratic_Gram_Product.certify @{term y1_g01} @{term y1_g01}
  @{thm y1_g01_literal} @{thm y1_g01_literal} @{binding y1_cross_square}\<close>

ML \<open>
  val checked = @{thms y1_cross_square};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
