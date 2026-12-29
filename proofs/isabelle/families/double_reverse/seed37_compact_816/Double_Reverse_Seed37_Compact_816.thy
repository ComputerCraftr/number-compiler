theory Double_Reverse_Seed37_Compact_816
  imports Double_Reverse_Seed37_Compact_792.Double_Reverse_Seed37_Compact_792
    Double_Reverse_Rail_Compact_Checkpoint.Double_Reverse_Rail_Compact_Checkpoint
begin

lemma rail_tick_subranges:
  "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow j 1 s =
    (if rail_compact_ready 17 (seed37_rail_right j) (seed37_rail_grow j) s then
       Some (rail_tick_prefix j s, rail_tick_windows j s 0 4 @
         (rail_tick_windows j s 4 9 @
         (rail_tick_windows j s 9 15 @ (rail_tick_windows j s 15 16 @
           rail_tick_windows j s 16 17))))
     else None)"
proof -
  have split: "[0..<17::nat] =
    [0..<4] @ ([4..<9] @ ([9..<15] @ ([15..<16] @ [16..<17])))"
    by code_simp
  show ?thesis
    by (simp only: One_nat_def rail_compact_run.simps rail_compact_step_def
      rail_tick_prefix_def rail_tick_windows_def rail_tick_source_def Let_def split map_append)
qed

ML \<open>
  val rail_checkpoint_geometry: Rail_Compact_Checkpoint.config =
    {run = @{term "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow"},
     initial = @{term rail_188_compact_initial}, parts = @{thm rail_tick_subranges},
     consts = [@{const_name rail_tick_prefix}, @{const_name rail_tick_windows},
       @{const_name rail_tick_source}, @{const_name seed37_rail_right},
       @{const_name seed37_rail_grow}],
     cut = 187, count = 17, period = 1152, segments = 5, label = "Seed37"};
\<close>

local_setup \<open>Rail_Compact_Checkpoint.issue rail_checkpoint_geometry (SOME ("rail_188_compact_checkpoint_792",792)) 816 "rail_188_compact_checkpoint_816"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_816};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
