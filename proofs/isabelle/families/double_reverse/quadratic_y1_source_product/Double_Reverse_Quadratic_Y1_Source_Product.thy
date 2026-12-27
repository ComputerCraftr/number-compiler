theory Double_Reverse_Quadratic_Y1_Source_Product
  imports Double_Reverse_Quadratic_Y1_Minors.Double_Reverse_Quadratic_Y1_Minors
begin

local_setup \<open>fn lthy =>
 let
  val conversion = Conv.arg_conv
    (Conv.arg1_conv (Conv.rewr_conv (mk_meta_eq @{thm mult.commute})))
  val result = Conv.fconv_rule conversion @{thm y1_K_times_scale}
  val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
    then () else error "Untrusted Y1 shared scale product"
 in snd (Local_Theory.note ((@{binding y1_scaled_square_literal}, []), [result]) lthy) end\<close>

ML \<open>
  val checked = @{thms y1_scaled_square_literal y1_K_times_scale height_int_pow1000 y1_K_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Y1 scaled source product";
\<close>
end
