theory Double_Reverse_Seed37_Compact_432
  imports Double_Reverse_Seed37_Compact_384.Double_Reverse_Seed37_Compact_384
begin

text \<open>Decompose one guarded transition before evaluating its outputs.
All pieces use the same source and clock. The two exterior windows stay
separate from the interior so that there is no implicit free inlet.\<close>

definition rail_tick_source where
  "rail_tick_source j s = rail_source_step 187 17 (seed37_rail_right j)
    (seed37_rail_grow j) (rail_compact_view s)"

definition rail_tick_prefix where
  "rail_tick_prefix j s = fst (rail_tick_source j s)"

lemma rail_tick_prefix_direct [code]:
  "rail_tick_prefix j s =
    (let x = fst s; buckets = (!) (snd s) in
      if seed37_rail_right j then
        if seed37_rail_grow j then 1 # take 186 (aperture_row x 0 True)
        else aperture_row x (5 * threshold5_digit (hd (hd (buckets 0)))) True
      else aperture_row x 0 False)"
  by (cases "seed37_rail_right j"; cases "seed37_rail_grow j";
      simp add: rail_tick_prefix_def rail_tick_source_def rail_source_step_def
        rail_compact_view_def Let_def)

definition rail_tick_windows where
  "rail_tick_windows j s a b = map (remdups \<circ> snd (rail_tick_source j s)) [a..<b]"

lemma rail_tick_windows_direct [code]:
  "rail_tick_windows j s a b =
    (let x = fst s; buckets = (!) (snd s) in
      if seed37_rail_right j then
        if seed37_rail_grow j then
          map (remdups \<circ> rail_coupled_growing_bucket x buckets) [a..<b]
        else map (remdups \<circ> rail_coupled_right_bucket 17 buckets) [a..<b]
      else map (remdups \<circ> rail_coupled_left_bucket x buckets) [a..<b])"
  by (cases "seed37_rail_right j"; cases "seed37_rail_grow j";
      simp add: rail_tick_windows_def rail_tick_source_def rail_source_step_def
        rail_compact_view_def Let_def)

lemma rail_tick_parts:
  "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow j 1 s =
    (if rail_compact_ready 17 (seed37_rail_right j) (seed37_rail_grow j) s then
       Some (rail_tick_prefix j s, rail_tick_windows j s 0 9 @
         (rail_tick_windows j s 9 15 @ (rail_tick_windows j s 15 16 @
           rail_tick_windows j s 16 17)))
     else None)"
proof -
  have split: "[0..<17::nat] = [0..<9] @ ([9..<15] @ ([15..<16] @ [16..<17]))"
    by code_simp
  show ?thesis
    by (simp only: One_nat_def rail_compact_run.simps rail_compact_step_def
      rail_tick_prefix_def rail_tick_windows_def rail_tick_source_def Let_def split map_append)
qed

ML_file "rail_tick_parts.ML"

local_setup \<open>Rail_Tick_Parts.prepare\<close>
local_setup \<open>Rail_Tick_Parts.issue (SOME ("rail_188_compact_checkpoint_384",384)) 432 "rail_188_compact_checkpoint_432"\<close>

ML \<open>
  val checked = @{thms rail_188_compact_checkpoint_432};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed37 compact checkpoint";
\<close>
end
