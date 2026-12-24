theory Double_Reverse_Height_Bits3_459
  imports Double_Reverse_Height_Mask.Double_Reverse_Height_Mask
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check (Local_Theory.target_of lthy)
      @{thm witness3_Z_def} @{thm witness3_K_def} 0 459 NONE
 in snd (Local_Theory.note ((@{binding prefix_3_459}, []), [th]) lthy) end\<close>


ML \<open>
  val checked = @{thms prefix_3_459};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
