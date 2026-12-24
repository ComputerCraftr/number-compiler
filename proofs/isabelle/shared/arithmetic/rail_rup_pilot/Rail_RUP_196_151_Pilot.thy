theory Rail_RUP_196_151_Pilot
  imports Rail_RUP_196_151
begin

text \<open>This is a bounded concrete refutation, not an interpretation of
  the formula as an orbit property. The tracked test checks that the data
  definitions are the importer's rendering of the retained artifact bytes;
  that executable check is not a HOL source-encoding theorem.\<close>

lemma rail_196_151_refutation:
  "rup_refutation rail_196_151_db rail_196_151_proof"
  unfolding rail_196_151_db_def rail_196_151_proof_def rup_flip_def
    rup_remaining_def
  by code_simp

theorem rail_196_151_unsatisfiable:
  "\<not> rup_model v rail_196_151_db"
  by (rule rup_refutation_sound[OF rail_196_151_refutation])

ML \<open>
 val checked = @{thms rail_196_151_refutation rail_196_151_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
