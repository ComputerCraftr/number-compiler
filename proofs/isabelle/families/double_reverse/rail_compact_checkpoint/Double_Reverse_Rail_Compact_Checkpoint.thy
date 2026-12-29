theory Double_Reverse_Rail_Compact_Checkpoint
  imports Double_Reverse_Rail_Compact_Lap.Double_Reverse_Rail_Compact_Lap
begin

lemma rail_compact_run_join:
  assumes first: "rail_compact_run cut count right grow 0 m initial = Some middle"
    and second: "rail_compact_run cut count right grow (0+m) n middle = Some terminal"
  shows "rail_compact_run cut count right grow 0 (m+n) initial = Some terminal"
  using first second by (simp only: rail_compact_run_add Option.bind.simps)

ML_file "rail_compact_checkpoint.ML"

ML \<open>
  val checked = @{thms rail_compact_run_join};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted compact checkpoint join";
\<close>

end
