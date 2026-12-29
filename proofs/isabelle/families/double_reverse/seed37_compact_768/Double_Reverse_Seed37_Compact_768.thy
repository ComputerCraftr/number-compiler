theory Double_Reverse_Seed37_Compact_768
  imports Double_Reverse_Seed37_Compact_744.Double_Reverse_Seed37_Compact_744
begin

local_setup \<open>Rail_Tick_Parts.issue (SOME ("rail_188_compact_checkpoint_744",744)) 768 "rail_188_compact_checkpoint_768"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_768};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
