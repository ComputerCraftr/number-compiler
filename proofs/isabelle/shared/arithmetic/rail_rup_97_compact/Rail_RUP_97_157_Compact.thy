theory Rail_RUP_97_157_Compact
  imports Rail_RUP_97_157 "Rail_RUP_Compact.Rail_RUP_Compact"
begin

text \<open>The full imported database and original hints are inputs to the
  checked projection. The ID list only selects referenced initial clauses.
  The source/render test checks exact artifact bytes outside the kernel;
  no physical source interpretation is asserted here.\<close>

definition rail_97_157_used :: "nat list" where
  "rail_97_157_used = [257,336,337,338,339,340,341,342,343,344,345,346,347,348,350,351,352,354,355,356,358,359,360,362,363,364,371,372,373,374,375,421,422,423,424,425,426,427,428,429,430,431,432]"

lemma rail_97_157_compact_refutation:
  "rup_compact_check rail_97_157_db rail_97_157_proof rail_97_157_used"
  unfolding rup_compact_check_def rail_97_157_db_def rail_97_157_proof_def
    rail_97_157_used_def rup_remap_hint_def rup_flip_def rup_remaining_def
  by code_simp

theorem rail_97_157_full_unsatisfiable:
  "\<not> rup_model v rail_97_157_db"
  by (rule rup_compact_sound[OF rail_97_157_compact_refutation])

ML \<open>
 val checked = @{thms rail_97_157_compact_refutation rail_97_157_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
