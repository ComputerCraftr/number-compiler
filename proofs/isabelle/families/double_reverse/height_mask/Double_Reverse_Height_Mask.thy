theory Double_Reverse_Height_Mask
  imports Double_Reverse_Height_Inputs.Double_Reverse_Height_Inputs
begin

text \<open>The mask logic and checker are inherited from the shared source
owner; these aliases retain the existing qualified theorem names.\<close>
lemmas mask_append = Double_Reverse_Height_Mask_Core.mask_append
lemmas mask_initial = Double_Reverse_Height_Mask_Core.mask_initial
lemmas mask_truncate = Double_Reverse_Height_Mask_Core.mask_truncate
lemmas mask_split = Double_Reverse_Height_Mask_Core.mask_split
lemmas mask_join = Double_Reverse_Height_Mask_Core.mask_join

ML \<open>
  val checked = @{thms mask_append mask_initial mask_truncate mask_split mask_join};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic local facts";
\<close>

end
