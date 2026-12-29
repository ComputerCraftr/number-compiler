theory Double_Reverse_Seed97_RUP_Entry
  imports Double_Reverse_Seed97_Entry_Rows.Double_Reverse_Seed97_Entry_Rows
begin

text \<open>The checkpoint is generated from the physical seed by the
  kernel-checked chunk issuer. The decoded LRAT rows are used as a target,
  not as an authority for the physical occurrence or for later returns.\<close>

abbreviation seed97_157_far where
  "seed97_157_far \<equiv> rev (seed97_tick 3450)"

lemma seed97_157_physical_prefix:
  "take 156 seed97_157_far = rail_97_157_source_words ! 4"
  unfolding seed97_3450_physical seed97_1725_literal
    rail_97_157_source_words_def
  by code_simp

lemma seed97_157_physical_windows:
  "map fst (take 6 rail_97_157_source_decoded_rows) =
    map (\<lambda>i. [take 5 (drop i (drop 156 (take 166 seed97_157_far)))]) [0..<6]"
  unfolding seed97_3450_physical seed97_1725_literal
    rail_97_157_source_decoded_rows_def rail_decode_rows_def
    rail_97_157_source_rows_def rail_shared_anchor_rows_def
    rail_97_157_source_entry_def rail_97_157_source_anchor_def
    rail_97_157_source_image_def rail_97_157_source_prefix_source_def
    rail_97_157_source_prefix_target_def rail_97_157_source_words_def
  by code_simp

theorem seed97_157_physical_entry_covered:
  assumes "i < 6"
  shows "take 5 (drop i (drop 156 (take 166 seed97_157_far))) \<in>
    set (snd (rail_97_157_source_decoded_rows ! i))"
proof -
  show ?thesis by (rule rail_entry_windows_covered[OF
    rail_97_157_source_words_included seed97_157_physical_windows seed97_entry_room assms])
qed

ML \<open>
  val checked = @{thms seed97_157_physical_prefix seed97_157_physical_windows
    seed97_157_physical_entry_covered};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed97 cut157 physical entry";
\<close>

end
