theory Double_Reverse_Quadratic_Y1_Diag
  imports Double_Reverse_Quadratic_Y1_Gram11.Double_Reverse_Quadratic_Y1_Gram11 Double_Reverse_Quadratic_Gram_Product.Double_Reverse_Quadratic_Gram_Product
begin
local_setup \<open>Quadratic_Gram_Product.certify @{term y1_g00} @{term y1_g11}
  @{thm y1_g00_literal} @{thm y1_g11_literal} @{binding y1_diag_product}\<close>

ML \<open>
  val checked = @{thms y1_diag_product};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
