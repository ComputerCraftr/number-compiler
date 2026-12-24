theory Double_Reverse_Height_Bits0_855
  imports Double_Reverse_Height_Bits0_684.Double_Reverse_Height_Bits0_684
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check (Local_Theory.target_of lthy)
      @{thm witness0_Z_def} @{thm witness0_K_def} 684 855 (SOME @{thm prefix_0_684})
 in snd (Local_Theory.note ((@{binding prefix_0_855}, []), [th]) lthy) end\<close>


ML \<open>
  val checked = @{thms prefix_0_855};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
