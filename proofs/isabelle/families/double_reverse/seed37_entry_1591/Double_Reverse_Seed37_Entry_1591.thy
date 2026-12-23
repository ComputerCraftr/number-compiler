theory Double_Reverse_Seed37_Entry_1591
  imports Double_Reverse_Seed37_Entry_720.Double_Reverse_Seed37_Entry_720
begin

local_setup \<open>Chunk_Entry.run_from [73] 720 1591 "seed37_1591"
  [(1591, "seed37_3181")] (SOME @{thm seed37_720_literal})\<close>

ML \<open>
  val checked = @{thms seed37_1591_literal seed37_1591_half_step
    seed37_3181 seed37_3181_previous};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 37 chunk checkpoint";
\<close>
end
