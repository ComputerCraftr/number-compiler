theory Double_Reverse_Seed37_Compact_528
  imports Double_Reverse_Seed37_Compact_480.Double_Reverse_Seed37_Compact_480
begin

local_setup \<open>Rail_Tick_Parts.issue (SOME ("rail_188_compact_checkpoint_480",480)) 528 "rail_188_compact_checkpoint_528"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_528};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
