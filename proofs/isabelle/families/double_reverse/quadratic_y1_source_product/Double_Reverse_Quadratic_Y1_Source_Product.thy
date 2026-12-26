theory Double_Reverse_Quadratic_Y1_Source_Product
  imports Double_Reverse_Quadratic_Y1_Minors.Double_Reverse_Quadratic_Y1_Minors
begin

local_setup \<open>Quadratic_Gram_Product.certify @{term "(10::int)^1000"} @{term y1_K}
  @{thm height_int_pow1000} @{thm y1_K_def} @{binding y1_scaled_square_literal}\<close>

ML \<open>
  val checked = @{thms y1_scaled_square_literal height_int_pow1000 y1_K_def};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 scaled source product";
\<close>
end
