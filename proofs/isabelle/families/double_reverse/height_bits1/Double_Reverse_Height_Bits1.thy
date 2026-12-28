theory Double_Reverse_Height_Bits1
  imports Double_Reverse_Height_Bits1_855.Double_Reverse_Height_Bits1_855
begin

local_setup \<open>fn lthy =>
 let val th = Height_Mask_Check.check_issued (Local_Theory.target_of lthy)
      @{thm witness1_Z_def} 855 999 (SOME @{thm prefix_1_855})
 in snd (Local_Theory.note ((@{binding mask_literal_1}, []), [th]) lthy) end\<close>

text \<open>The numerical mask is issued by the segmented checked source,
not stored as an independent input. Downstream numeral consumers reuse this
fact without repeating the mask computation.\<close>

local_setup \<open>fn lthy =>
 let
  val ctxt = Local_Theory.target_of lthy
  val rules = @{thms witness1_K_def witness1_Z_def mask_literal_1 of_nat_numeral}
  val ss = fold Simplifier.add_simp rules (put_simpset HOL_basic_ss ctxt)
  val result = Simplifier.rewrite ss (Thm.cterm_of ctxt @{term witness1_K})
  val _ = HOLogic.dest_number (Thm.term_of (Thm.rhs_of result))
  val fact = result RS @{thm meta_eq_to_obj_eq}
  val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
    then () else error "Untrusted source-issued Y1 mask"
 in snd (Local_Theory.note ((@{binding witness1_K_literal}, []), [fact]) lthy) end\<close>

lemma witness1_mask: "int (height_mask_digits 999 (witness1_Z mod 10^999)) = witness1_K"
  by (simp only: witness1_Z_def witness1_K_def mask_literal_1 of_nat_numeral)

ML \<open>
  val checked = @{thms witness1_mask witness1_K_literal};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted decimal threshold mask";
\<close>
end
