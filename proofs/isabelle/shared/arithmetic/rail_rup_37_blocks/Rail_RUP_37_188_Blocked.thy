theory Rail_RUP_37_188_Blocked
  imports Rail_RUP_37_188 "Rail_RUP_Blocks.Rail_RUP_Blocks"
begin

definition rail_37_188_small_db :: rup_db where
  "rail_37_188_small_db = rup_selected_blocks rail_37_188_blocks"

definition rail_37_188_small_proof :: "rup_line list" where
  "rail_37_188_small_proof = [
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
  ([(272,False)],[33,32]),
  ([(273,False)],[35,34]),
  ([(274,False)],[37,36]),
  ([(275,False)],[39,38]),
  ([(276,False)],[41,40]),
  ([(277,False)],[43,42]),
  ([(278,False)],[45,44]),
  ([(279,False)],[47,46]),
  ([(280,False)],[49,48]),
  ([(281,False)],[51,50]),
  ([(282,False)],[53,52]),
  ([(283,False)],[55,54]),
  ([(284,False)],[57,56]),
  ([(285,False)],[59,58]),
  ([(286,False)],[61,60]),
  ([(287,False)],[63,62]),
  ([(288,False)],[65,66,67,64]),
  ([(289,False)],[69,70,71,68]),
  ([(290,False)],[73,74,75,76,77,78,79,72]),
  ([(291,False)],[81,80]),
  ([],[82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,1])]"


text \<open>Both databases derive from one ordered list of clause blocks.
  The smaller proof is independently checked in the kernel. It is not
  asserted in HOL to be a transformation of the original LRAT trace.\<close>

lemma rail_37_188_full_blocks:
  "rail_37_188_db = concat (map snd rail_37_188_blocks)"
  by (rule rail_37_188_db_def)

lemma rail_37_188_selected_blocks:
  "rail_37_188_small_db = rup_selected_blocks rail_37_188_blocks"
  by (rule rail_37_188_small_db_def)

lemma rail_37_188_small_refutation:
  "rup_refutation rail_37_188_small_db rail_37_188_small_proof"
  unfolding rail_37_188_small_db_def rail_37_188_small_proof_def
    rup_flip_def rup_remaining_def
  apply (simp only: rail_37_188_blocks_def rup_selected_blocks.simps append.simps if_True if_False)
  by code_simp

theorem rail_37_188_full_unsatisfiable:
  "\<not> rup_model v rail_37_188_db"
  by (rule rup_blocks_unsatisfiable[OF rail_37_188_full_blocks
      rail_37_188_selected_blocks rail_37_188_small_refutation])

ML \<open>
 val checked = @{thms rail_37_188_blocks_def rail_37_188_small_db_def rail_37_188_small_proof_def
   rail_37_188_full_blocks rail_37_188_selected_blocks
   rail_37_188_small_refutation rail_37_188_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
