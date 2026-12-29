theory Double_Reverse_Seed37_Compact_840
  imports Double_Reverse_Seed37_Compact_816.Double_Reverse_Seed37_Compact_816
begin

local_setup \<open>Rail_Compact_Checkpoint.issue rail_checkpoint_geometry (SOME ("rail_188_compact_checkpoint_816",816)) 840 "rail_188_compact_checkpoint_840"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_840};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
