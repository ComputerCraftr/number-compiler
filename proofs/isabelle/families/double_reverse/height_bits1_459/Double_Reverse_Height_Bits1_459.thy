theory Double_Reverse_Height_Bits1_459
  imports Double_Reverse_Height_Mask.Double_Reverse_Height_Mask
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check (Local_Theory.target_of lthy)
      @{thm witness1_Z_def} @{thm witness1_K_def} 0 459 NONE
 in snd (Local_Theory.note ((@{binding prefix_1_459}, []), [th]) lthy) end\<close>


ML \<open>
  val checked = @{thms prefix_1_459};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
