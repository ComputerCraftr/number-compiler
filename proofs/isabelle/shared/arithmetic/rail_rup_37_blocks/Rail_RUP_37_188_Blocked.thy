theory Rail_RUP_37_188_Blocked
  imports Rail_RUP_37_188_Projection
begin

text \<open>The equations compare the complete imported database with the
  ordered block witness, and the selected blocks with the smaller database.
  The smaller proof is independently checked in the kernel. It is not
  asserted in HOL to be a transformation of the original LRAT trace.\<close>

lemma rail_37_188_full_blocks:
  "rail_37_188_db = concat (map snd rail_37_188_blocks)"
  unfolding rail_37_188_db_def rail_37_188_blocks_def by simp

lemma rail_37_188_selected_blocks:
  "rail_37_188_small_db = rup_selected_blocks rail_37_188_blocks"
  unfolding rail_37_188_small_db_def rail_37_188_blocks_def by simp

lemma rail_37_188_small_refutation:
  "rup_refutation rail_37_188_small_db rail_37_188_small_proof"
  unfolding rail_37_188_small_db_def rail_37_188_small_proof_def
    rup_flip_def rup_remaining_def
  by code_simp

theorem rail_37_188_full_unsatisfiable:
  "\<not> rup_model v rail_37_188_db"
  by (rule rup_blocks_unsatisfiable[OF rail_37_188_full_blocks
      rail_37_188_selected_blocks rail_37_188_small_refutation])

ML \<open>
 val checked = @{thms rail_37_188_full_blocks rail_37_188_selected_blocks
   rail_37_188_small_refutation rail_37_188_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
