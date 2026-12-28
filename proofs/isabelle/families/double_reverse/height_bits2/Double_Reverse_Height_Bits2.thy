theory Double_Reverse_Height_Bits2
  imports Double_Reverse_Height_Bits2_855.Double_Reverse_Height_Bits2_855
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check_issued (Local_Theory.target_of lthy)
      @{thm witness2_Z_def} 855 999 (SOME @{thm prefix_2_855})
 in snd (Local_Theory.note ((@{binding mask_literal_2}, []), [th]) lthy) end\<close>

text \<open>The numerical mask is issued by the segmented checked source.\<close>

local_setup \<open>Height_Mask_Check.publish_issued @{thm witness2_K_def} @{thm witness2_Z_def}
  @{thm mask_literal_2} @{term witness2_K} @{binding witness2_K_literal}\<close>

lemma witness2_mask: "int (height_mask_digits 999 (witness2_Z mod 10^999)) = witness2_K"
  by (simp only: witness2_Z_def witness2_K_def mask_literal_2 of_nat_numeral)

ML \<open>
  val checked = @{thms witness2_mask witness2_K_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted decimal threshold mask";
\<close>
end
