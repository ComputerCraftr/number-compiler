theory Double_Reverse_Height_Bits3
  imports Double_Reverse_Height_Bits3_855.Double_Reverse_Height_Bits3_855
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check_issued (Local_Theory.target_of lthy)
      @{thm witness3_Z_def} 855 999 (SOME @{thm prefix_3_855})
 in snd (Local_Theory.note ((@{binding mask_literal_3}, []), [th]) lthy) end\<close>

text \<open>The numerical mask is issued by the segmented checked source.\<close>

local_setup \<open>Height_Mask_Check.publish_issued @{thm witness3_K_def} @{thm witness3_Z_def}
  @{thm mask_literal_3} @{term witness3_K} @{binding witness3_K_literal}\<close>

lemma witness3_mask: "int (height_mask_digits 999 (witness3_Z mod 10^999)) = witness3_K"
  by (simp only: witness3_Z_def witness3_K_def mask_literal_3 of_nat_numeral)

ML \<open>
  val checked = @{thms witness3_mask witness3_K_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted decimal threshold mask";
\<close>
end
