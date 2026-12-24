theory Double_Reverse_Height_Bits2_684
  imports Double_Reverse_Height_Bits2_459.Double_Reverse_Height_Bits2_459
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check (Local_Theory.target_of lthy)
      @{thm witness2_Z_def} @{thm witness2_K_def} 459 684 (SOME @{thm prefix_2_459})
 in snd (Local_Theory.note ((@{binding prefix_2_684}, []), [th]) lthy) end\<close>


ML \<open>
  val checked = @{thms prefix_2_684};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
