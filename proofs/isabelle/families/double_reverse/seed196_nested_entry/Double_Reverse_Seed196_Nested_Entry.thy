theory Double_Reverse_Seed196_Nested_Entry
  imports Double_Reverse_Cut_Guards.Double_Reverse_Chunk_Driver
begin

text \<open>The recorded half step is physical tick 3005. The kernel checks
all chunk recurrence steps from the literal seed.\<close>
local_setup \<open>Chunk_Entry.run [691] 1503 "seed196_tick_3006" [(1503, "seed196_tick_3005_half_step")]\<close>

ML \<open>
  val checked = @{thms seed196_tick_3005_half_step seed196_tick_3005_half_step_previous};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 196 nested entry";
\<close>
end
