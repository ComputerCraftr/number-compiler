theory Double_Reverse_Height_Bits1
  imports Double_Reverse_Height_Bits1_855.Double_Reverse_Height_Bits1_855
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check (Local_Theory.target_of lthy)
      @{thm witness1_Z_def} @{thm witness1_K_def} 855 999 (SOME @{thm prefix_1_855})
 in snd (Local_Theory.note ((@{binding mask_literal_1}, []), [th]) lthy) end\<close>

lemma witness1_mask: "int (height_mask_digits 999 (witness1_Z mod 10^999)) = witness1_K"
  by (simp only: witness1_Z_def witness1_K_def mask_literal_1 of_nat_numeral)

ML \<open>
  val checked = @{thms witness1_mask};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted decimal threshold mask";
\<close>
end
