theory Double_Reverse_Seed97_Chunk_1725
  imports Double_Reverse_Seed97_Chunk_1152.Double_Reverse_Seed97_Chunk_1152
begin

text \<open>Continue only the checked predecessor from this seed and clock.\<close>

local_setup \<open>Chunk_Entry.run_from [79] 1152 1725 "seed97_1725" [] (SOME @{thm seed97_1152_literal})\<close>

ML \<open>
  val checked = @{thms seed97_1725_literal seed97_1725_half_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 97 chunk checkpoint";
\<close>

end
