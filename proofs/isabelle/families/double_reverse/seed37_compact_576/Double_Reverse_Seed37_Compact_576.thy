theory Double_Reverse_Seed37_Compact_576
  imports Double_Reverse_Seed37_Compact_528.Double_Reverse_Seed37_Compact_528
begin

local_setup \<open>Rail_Tick_Parts.issue (SOME ("rail_188_compact_checkpoint_528",528)) 576 "rail_188_compact_checkpoint_576"\<close>

lemma rail_188_compact_half_lap:
  "\<exists>state. rail_compact_run 187 17 seed37_rail_right seed37_rail_grow
    0 576 rail_188_compact_initial = Some state"
  by (rule exI, rule rail_188_compact_checkpoint_576)

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_576 rail_188_compact_half_lap};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
