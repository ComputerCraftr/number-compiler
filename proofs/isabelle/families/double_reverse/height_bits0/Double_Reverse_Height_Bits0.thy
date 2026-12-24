theory Double_Reverse_Height_Bits0
  imports Double_Reverse_Height_Bits0_855.Double_Reverse_Height_Bits0_855
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check (Local_Theory.target_of lthy)
      @{thm witness0_Z_def} @{thm witness0_K_def} 855 999 (SOME @{thm prefix_0_855})
 in snd (Local_Theory.note ((@{binding mask_literal_0}, []), [th]) lthy) end\<close>

lemma witness0_mask: "int (height_mask_digits 999 (witness0_Z mod 10^999)) = witness0_K"
  by (simp only: witness0_Z_def witness0_K_def mask_literal_0 of_nat_numeral)

ML \<open>
  val checked = @{thms witness0_mask};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted decimal threshold mask";
\<close>
end
