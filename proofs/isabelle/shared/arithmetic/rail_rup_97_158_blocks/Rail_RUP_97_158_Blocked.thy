theory Rail_RUP_97_158_Blocked
  imports Rail_RUP_97_158_Projection
begin

text \<open>Both databases derive from one ordered list of clause blocks.
  The smaller proof is independently checked in the kernel. It is not
  asserted in HOL to be a transformation of the original LRAT trace.\<close>

lemma rail_97_158_full_blocks:
  "rail_97_158_db = concat (map snd rail_97_158_blocks)"
  by (rule rail_97_158_db_def)

lemma rail_97_158_selected_blocks:
  "rail_97_158_small_db = rup_selected_blocks rail_97_158_blocks"
  by (rule rail_97_158_small_db_def)

lemma rail_97_158_small_refutation:
  "rup_refutation rail_97_158_small_db rail_97_158_small_proof"
  unfolding rail_97_158_small_db_def rail_97_158_small_proof_def
    rup_flip_def rup_remaining_def
  apply (simp only: rail_97_158_blocks_def rup_selected_blocks.simps append.simps if_True if_False)
  by code_simp

theorem rail_97_158_full_unsatisfiable:
  "\<not> rup_model v rail_97_158_db"
  by (rule rup_blocks_unsatisfiable[OF rail_97_158_full_blocks
      rail_97_158_selected_blocks rail_97_158_small_refutation])

ML \<open>
 val checked = @{thms rail_97_158_full_blocks rail_97_158_selected_blocks
   rail_97_158_small_refutation rail_97_158_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
