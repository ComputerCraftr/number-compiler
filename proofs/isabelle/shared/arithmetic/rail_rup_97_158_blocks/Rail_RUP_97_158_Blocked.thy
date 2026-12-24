theory Rail_RUP_97_158_Blocked
  imports Rail_RUP_97_158 "Rail_RUP_Blocks.Rail_RUP_Blocks"
begin

definition rail_97_158_small_db :: rup_db where
  "rail_97_158_small_db = rup_selected_blocks rail_97_158_blocks"

definition rail_97_158_small_proof :: "rup_line list" where
  "rail_97_158_small_proof = [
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
  ([(281,False)],[51,52,50]),
  ([(282,False)],[54,55,56,57,58,59,53]),
  ([(283,False)],[61,60]),
  ([],[62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,1])]"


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
 val checked = @{thms rail_97_158_blocks_def rail_97_158_small_db_def rail_97_158_small_proof_def
   rail_97_158_full_blocks rail_97_158_selected_blocks
   rail_97_158_small_refutation rail_97_158_full_unsatisfiable};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
