theory Double_Reverse_Quadratic_Y1_Det
  imports Double_Reverse_Quadratic_Y1_Inputs.Double_Reverse_Quadratic_Y1_Inputs
begin
local_setup \<open>fn lthy =>
 let
  val defs = [[@{thm y1_u00_def}, @{thm y1_u01_def}, @{thm y1_u02_def}],
    [@{thm y1_u10_def}, @{thm y1_u11_def}, @{thm y1_u12_def}],
    [@{thm y1_u20_def}, @{thm y1_u21_def}, @{thm y1_u22_def}]]
  val th = Height_Determinant.certify (Local_Theory.target_of lthy) defs
 in snd (Local_Theory.note ((@{binding y1_expanded_unit}, []), [th]) lthy) end\<close>
lemma y1_det_unit: "y1_det = 1 \<or> y1_det = -1"
  unfolding y1_det_def det_three_def y1_u00_def y1_u01_def y1_u02_def y1_u10_def y1_u11_def y1_u12_def y1_u20_def y1_u21_def y1_u22_def
  by (rule disjI2, rule y1_expanded_unit)
ML \<open>
  val checked = @{thms y1_det_unit};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted quadratic witness determinant";
\<close>
end
