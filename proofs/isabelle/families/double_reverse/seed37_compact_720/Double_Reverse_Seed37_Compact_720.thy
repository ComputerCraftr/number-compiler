theory Double_Reverse_Seed37_Compact_720
  imports Double_Reverse_Seed37_Compact_696.Double_Reverse_Seed37_Compact_696
begin

local_setup \<open>Rail_Tick_Parts.issue (SOME ("rail_188_compact_checkpoint_696",696)) 720 "rail_188_compact_checkpoint_720"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_720};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
