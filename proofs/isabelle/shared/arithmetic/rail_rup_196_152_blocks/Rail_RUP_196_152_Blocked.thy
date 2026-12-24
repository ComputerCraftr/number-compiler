theory Rail_RUP_196_152_Blocked
  imports Rail_RUP_196_152_Projection
begin

text \<open>Both databases derive from one ordered list of clause blocks.
  The smaller proof is independently checked in the kernel. It is not
  asserted in HOL to be a transformation of the original LRAT trace.\<close>

lemma rail_196_152_full_blocks:
  "rail_196_152_db = concat (map snd rail_196_152_blocks)"
  by (rule rail_196_152_db_def)

lemma rail_196_152_selected_blocks:
  "rail_196_152_small_db = rup_selected_blocks rail_196_152_blocks"
  by (rule rail_196_152_small_db_def)

lemma rail_196_152_small_refutation:
  "rup_refutation rail_196_152_small_db rail_196_152_small_proof"
  unfolding rail_196_152_small_db_def rail_196_152_small_proof_def
    rup_flip_def rup_remaining_def
  apply (simp only: rail_196_152_blocks_def rup_selected_blocks.simps append.simps if_True if_False)
  by code_simp

theorem rail_196_152_full_unsatisfiable:
  "\<not> rup_model v rail_196_152_db"
  by (rule rup_blocks_unsatisfiable[OF rail_196_152_full_blocks
      rail_196_152_selected_blocks rail_196_152_small_refutation])

ML \<open>
 val checked = @{thms rail_196_152_full_blocks rail_196_152_selected_blocks
   rail_196_152_small_refutation rail_196_152_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
