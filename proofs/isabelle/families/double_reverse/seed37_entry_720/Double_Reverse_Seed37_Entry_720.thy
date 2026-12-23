theory Double_Reverse_Seed37_Entry_720
  imports Double_Reverse_Cut_Guards.Double_Reverse_Chunk_Driver
begin

local_setup \<open>Chunk_Entry.run_from [73] 0 720 "seed37_720" [] NONE\<close>

ML \<open>
  val checked = @{thms seed37_720_literal seed37_720_half_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 37 chunk checkpoint";
\<close>
end
