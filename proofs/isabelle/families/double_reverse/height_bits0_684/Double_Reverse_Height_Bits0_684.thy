theory Double_Reverse_Height_Bits0_684
  imports Double_Reverse_Height_Bits0_459.Double_Reverse_Height_Bits0_459
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check (Local_Theory.target_of lthy)
      @{thm witness0_Z_def} @{thm witness0_K_def} 459 684 (SOME @{thm prefix_0_459})
 in snd (Local_Theory.note ((@{binding prefix_0_684}, []), [th]) lthy) end\<close>


ML \<open>
  val checked = @{thms prefix_0_684};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
