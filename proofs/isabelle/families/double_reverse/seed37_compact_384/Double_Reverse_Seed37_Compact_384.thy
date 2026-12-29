theory Double_Reverse_Seed37_Compact_384
  imports Double_Reverse_Seed37_Compact_192.Double_Reverse_Seed37_Compact_192
begin

local_setup \<open>Seed37_Compact_Checkpoint.issue (SOME ("rail_188_compact_checkpoint_192",192)) 384 "rail_188_compact_checkpoint_384"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_384};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
