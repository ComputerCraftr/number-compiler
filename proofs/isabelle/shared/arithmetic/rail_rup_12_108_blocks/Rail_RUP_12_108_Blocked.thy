theory Rail_RUP_12_108_Blocked
  imports Rail_RUP_12_108_Projection
begin

text \<open>The equations compare the complete imported database with the
  ordered block witness, and the selected blocks with the smaller database.
  The smaller proof is independently checked in the kernel. It is not
  asserted in HOL to be a transformation of the original LRAT trace.\<close>

lemma rail_12_108_full_blocks:
  "rail_12_108_db = concat (map snd rail_12_108_blocks)"
  unfolding rail_12_108_db_def rail_12_108_blocks_def by simp

lemma rail_12_108_selected_blocks:
  "rail_12_108_small_db = rup_selected_blocks rail_12_108_blocks"
  unfolding rail_12_108_small_db_def rail_12_108_blocks_def by simp

lemma rail_12_108_small_refutation:
  "rup_refutation rail_12_108_small_db rail_12_108_small_proof"
  unfolding rail_12_108_small_db_def rail_12_108_small_proof_def
    rup_flip_def rup_remaining_def
  by code_simp

theorem rail_12_108_full_unsatisfiable:
  "\<not> rup_model v rail_12_108_db"
  by (rule rup_blocks_unsatisfiable[OF rail_12_108_full_blocks
      rail_12_108_selected_blocks rail_12_108_small_refutation])

ML \<open>
 val checked = @{thms rail_12_108_full_blocks rail_12_108_selected_blocks
   rail_12_108_small_refutation rail_12_108_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
