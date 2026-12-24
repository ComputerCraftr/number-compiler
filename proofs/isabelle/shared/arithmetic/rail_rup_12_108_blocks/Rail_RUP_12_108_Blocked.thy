theory Rail_RUP_12_108_Blocked
  imports Rail_RUP_12_108 "Rail_RUP_Blocks.Rail_RUP_Blocks"
begin

definition rail_12_108_small_db :: rup_db where
  "rail_12_108_small_db = rup_selected_blocks rail_12_108_blocks"

definition rail_12_108_small_proof :: "rup_line list" where
  "rail_12_108_small_proof = [
  ([(257,False)],[3,2]),
  ([(258,False)],[5,4]),
  ([(259,False)],[7,6]),
  ([(260,False)],[9,8]),
  ([(261,False)],[11,10]),
  ([(262,False)],[13,12]),
  ([(263,False)],[15,14]),
  ([(264,False)],[17,16]),
  ([(265,False)],[19,18]),
  ([(266,False)],[21,20]),
  ([(267,False)],[23,22]),
  ([(268,False)],[25,24]),
  ([(269,False)],[27,26]),
  ([(270,False)],[29,28]),
  ([(271,False)],[31,30]),
  ([(272,False)],[33,34,32]),
  ([(273,False)],[36,37,35]),
  ([(274,False)],[39,40,41,38]),
  ([(275,False)],[43,44,45,46,47,42]),
  ([(276,False)],[49,50,51,52,53,54,55,56,57,58,48]),
  ([(277,False)],[60,59]),
  ([],[61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,1])]"


text \<open>Both databases derive from one ordered list of clause blocks.
  The smaller proof is independently checked in the kernel. It is not
  asserted in HOL to be a transformation of the original LRAT trace.\<close>

lemma rail_12_108_full_blocks:
  "rail_12_108_db = concat (map snd rail_12_108_blocks)"
  by (rule rail_12_108_db_def)

lemma rail_12_108_selected_blocks:
  "rail_12_108_small_db = rup_selected_blocks rail_12_108_blocks"
  by (rule rail_12_108_small_db_def)

lemma rail_12_108_small_refutation:
  "rup_refutation rail_12_108_small_db rail_12_108_small_proof"
  unfolding rail_12_108_small_db_def rail_12_108_small_proof_def
    rup_flip_def rup_remaining_def
  apply (simp only: rail_12_108_blocks_def rup_selected_blocks.simps append.simps if_True if_False)
  by code_simp

theorem rail_12_108_full_unsatisfiable:
  "\<not> rup_model v rail_12_108_db"
  by (rule rup_blocks_unsatisfiable[OF rail_12_108_full_blocks
      rail_12_108_selected_blocks rail_12_108_small_refutation])

ML \<open>
 val checked = @{thms rail_12_108_blocks_def rail_12_108_small_db_def rail_12_108_small_proof_def
   rail_12_108_full_blocks rail_12_108_selected_blocks
   rail_12_108_small_refutation rail_12_108_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
