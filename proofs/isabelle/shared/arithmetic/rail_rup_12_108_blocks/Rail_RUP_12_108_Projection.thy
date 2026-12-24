theory Rail_RUP_12_108_Projection
  imports Rail_RUP_12_108 "Rail_RUP_Blocks.Rail_RUP_Blocks"
begin

text \<open>Untrusted projection witness; no source theorem is asserted.\<close>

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

ML \<open>
 val checked = @{thms rail_12_108_blocks_def rail_12_108_small_db_def rail_12_108_small_proof_def};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
