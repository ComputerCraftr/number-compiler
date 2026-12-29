theory Double_Reverse_Seed97_Chunk_576
  imports Double_Reverse_Seed97_Chunk_Source.Double_Reverse_Seed97_Chunk_Source
begin

text \<open>Continue only the checked predecessor from this seed and clock.\<close>

local_setup \<open>Chunk_Entry.run_from [79] 0 576 "seed97_576" [] NONE\<close>

ML \<open>
  val checked = @{thms seed97_576_literal seed97_576_half_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 97 chunk checkpoint";
\<close>

end
