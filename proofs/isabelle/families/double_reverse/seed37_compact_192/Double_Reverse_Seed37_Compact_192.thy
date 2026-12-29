theory Double_Reverse_Seed37_Compact_192
  imports Double_Reverse_Seed37_Compact_Base.Double_Reverse_Seed37_Compact_Base
begin

local_setup \<open>Seed37_Compact_Checkpoint.issue NONE 192 "rail_188_compact_checkpoint_192"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_192};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
