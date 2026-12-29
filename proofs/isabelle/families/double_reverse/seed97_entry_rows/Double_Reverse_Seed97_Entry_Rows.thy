theory Double_Reverse_Seed97_Entry_Rows
  imports Double_Reverse_Seed97_Chunk_1725.Double_Reverse_Seed97_Chunk_1725
    Double_Reverse_Rail_Entry_General.Double_Reverse_Rail_Entry_General
    Rail_RUP_97_157_Source.Rail_RUP_97_157_Source
begin

lemma seed97_entry_room: "6 \<le> length rail_97_157_source_decoded_rows"
    unfolding rail_97_157_source_decoded_rows_def rail_decode_rows_def
      rail_97_157_source_rows_def rail_shared_anchor_rows_def
      rail_97_157_source_entry_def rail_97_157_source_anchor_def
      rail_97_157_source_image_def rail_97_157_source_prefix_source_def
      rail_97_157_source_prefix_target_def
    by simp

ML \<open>
  val checked = @{thms seed97_entry_room};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed97 decoded entry rows";
\<close>

end
