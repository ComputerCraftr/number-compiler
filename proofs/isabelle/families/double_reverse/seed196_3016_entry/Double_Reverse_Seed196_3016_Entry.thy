theory Double_Reverse_Seed196_3016_Entry
  imports Double_Reverse_Seed196_Nested_Entry.Double_Reverse_Seed196_Nested_Entry
begin

text \<open>Continue the kernel-proved 3004 checkpoint by six chunk pairs.
The resulting 3016 chunk row still requires a physical-width and orientation
binding before it can authorize aperture admission.\<close>

local_setup \<open>Chunk_Entry.run_from [691] 1502 1508 "seed196_tick_3016" [(1508,"seed196_tick_3015")]
  (SOME @{thm seed196_tick_3005_half_step_previous})\<close>

ML \<open>
 val checked = @{thms seed196_tick_3016_literal seed196_tick_3015 seed196_tick_3015_previous};
 val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
   then () else error "Untrusted resumed chunk entry";
\<close>
end
