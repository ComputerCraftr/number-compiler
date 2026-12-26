theory Double_Reverse_Seed12_RUP_Entry
  imports Double_Reverse_Seed12_Slices.Double_Reverse_Seed12_Slices
    Double_Reverse_Rail_Entry_General.Double_Reverse_Rail_Entry_General
    Rail_RUP_12_108_Source.Rail_RUP_12_108_Source
begin

text \<open>At tick 1576 the complementary chart is the reversal of the
canonical physical row. The first 107 digits form the driver prefix and the
next 14 form the literal entry aperture. The imported RUP inclusion is used
only for entry membership, not as a physical transition or return theorem.\<close>

lemmas seed12_rup_rows =
  rail_12_108_source_decoded_rows_def
  rail_decode_rows_def
  rail_12_108_source_rows_def
  rail_shared_anchor_rows_def
  rail_12_108_source_entry_def
  rail_12_108_source_anchor_def
  rail_12_108_source_image_def
  rail_12_108_source_prefix_source_def
  rail_12_108_source_prefix_target_def

lemma seed12_rup_physical_prefix:
  "take 107 (rev seed12_origin) = rail_12_108_source_words ! 7"
proof -
  have "take 107 (take 121 (rev seed12_origin)) = rail_12_108_source_words ! 7"
    by (subst seed12_boundaries(1), simp add: decode_b3_list_def decode_b3_def
        rail_12_108_source_words_def)
  then show ?thesis by simp
qed

lemma seed12_rup_prefix_row:
  "rail_12_108_source_decoded_rows ! 20 =
    ([take 107 (rev seed12_origin)], [take 107 (rev seed12_origin)])"
  by (simp only: seed12_rup_physical_prefix, simp add: seed12_rup_rows)

lemma seed12_rup_entry_windows:
  "map fst (take 10 rail_12_108_source_decoded_rows) =
    map (\<lambda>i. [take 5 (drop i (drop 107 (take 121 (rev seed12_origin))))]) [0..<10]"
  by (subst seed12_initial_aperture,
      simp add: seed12_rup_rows rail_12_108_source_words_def upt_rec)

theorem seed12_rup_physical_entry_covered:
  assumes "i < 10"
  shows "take 5 (drop i (drop 107 (take 121 (rev seed12_origin)))) \<in>
    set (snd (rail_12_108_source_decoded_rows ! i))"
proof -
  have length: "length rail_12_108_source_decoded_rows = 21"
    by (simp add: seed12_rup_rows)
  show ?thesis
    by (rule rail_entry_windows_covered[OF rail_12_108_source_words_included
          seed12_rup_entry_windows _ assms]) (simp add: length)
qed

ML \<open>
  val checked = @{thms seed12_rup_physical_prefix seed12_rup_prefix_row seed12_rup_entry_windows
    seed12_rup_physical_entry_covered};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 12 RUP entry";
\<close>

end
