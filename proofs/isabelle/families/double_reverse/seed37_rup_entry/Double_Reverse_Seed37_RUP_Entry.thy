theory Double_Reverse_Seed37_RUP_Entry
  imports Double_Reverse_Seed37_Physical_Entry.Double_Reverse_Seed37_Physical_Entry
    Double_Reverse_Rail_Entry_General.Double_Reverse_Rail_Entry_General
    Rail_RUP_37_188_Source.Rail_RUP_37_188_Source
    Double_Reverse_Rail_Coupled.Double_Reverse_Rail_Coupled
begin

text \<open>Bind both sides of the cut to the same physical checkpoint. The
anchor is exactly the union of the entry and the claimed image at each
position. Assigning a physical successor to the image still needs a driver
and a transport proof over the complete lap.\<close>

lemmas rail_188_rows =
  rail_37_188_source_decoded_rows_def rail_decode_rows_def
  rail_37_188_source_rows_def rail_shared_anchor_rows_def
  rail_37_188_source_entry_def rail_37_188_source_anchor_def
  rail_37_188_source_image_def rail_37_188_source_prefix_source_def
  rail_37_188_source_prefix_target_def

abbreviation rail_188_aperture where
  "rail_188_aperture \<equiv> drop 187 (take 208 (rev seed37_origin))"

lemma rail_188_physical_prefix:
  "rail_37_188_source_decoded_rows ! 34 =
    ([take 187 (rev seed37_origin)], [take 187 (rev seed37_origin)])"
proof -
  have "take 187 (take 208 (rev seed37_origin)) = rail_37_188_source_words ! 17"
    by (subst seed37_3181_boundaries(1), simp add: decode_b3_list_def decode_b3_def
        rail_37_188_source_words_def)
  then have prefix: "take 187 (rev seed37_origin) = rail_37_188_source_words ! 17" by simp
  show ?thesis by (simp only: prefix, simp add: rail_188_rows)
qed

lemma rail_188_physical_entry:
  "map fst (take 17 rail_37_188_source_decoded_rows) =
    map (\<lambda>i. [take 5 (drop i rail_188_aperture)]) [0..<17]"
  by (subst seed37_3181_aperture, simp add: rail_188_rows rail_37_188_source_words_def upt_rec)

lemma rail_188_partition:
  "list_all (\<lambda>i. snd (rail_37_188_source_decoded_rows ! (17+i)) =
                   snd (rail_37_188_source_decoded_rows ! i) \<and>
      set (snd (rail_37_188_source_decoded_rows ! i)) =
        set (fst (rail_37_188_source_decoded_rows ! i)) \<union>
        set (fst (rail_37_188_source_decoded_rows ! (17+i)))) [0..<17]"
  by (simp add: rail_188_rows upt_rec insert_commute)

theorem rail_188_physical_entry_covered:
  assumes ix: "i < 17"
  shows "take 5 (drop i rail_188_aperture) \<in> set (snd (rail_37_188_source_decoded_rows ! i))"
    and "take 5 (drop i rail_188_aperture) \<in> set (snd (rail_37_188_source_decoded_rows ! (17+i)))"
proof -
  have room: "17 \<le> length rail_37_188_source_decoded_rows" by (simp add: rail_188_rows)
  show member: "take 5 (drop i rail_188_aperture) \<in> set (snd (rail_37_188_source_decoded_rows ! i))"
    by (rule rail_entry_windows_covered[OF rail_37_188_source_words_included
      rail_188_physical_entry room ix])
  show "take 5 (drop i rail_188_aperture) \<in> set (snd (rail_37_188_source_decoded_rows ! (17+i)))"
    using rail_188_partition member ix unfolding list_all_iff by auto
qed

text \<open>The certified entry windows and prefix belong to the same
oriented physical source. This is the initial state for the shared coupled
rail transport; it does not assert a returning phase cover.\<close>
theorem rail_188_source_coupled_entry:
  "rail_coupled 187 17 (\<lambda>i. snd (rail_37_188_source_decoded_rows ! i))
    (hd (fst (rail_37_188_source_decoded_rows ! 34))) (rev seed37_origin)"
proof -
  have prefix: "hd (fst (rail_37_188_source_decoded_rows ! 34)) = take 187 (rev seed37_origin)"
    using rail_188_physical_prefix by simp
  have windows: "seed37_five_window (rev seed37_origin) (187+i) \<in>
      set (snd (rail_37_188_source_decoded_rows ! i))" if ix: "i < 17" for i
  proof -
    have room: "5 \<le> 208-187-i" using ix by arith
    have aperture: "take 5 (drop i rail_188_aperture) =
        seed37_five_window (rev seed37_origin) (187+i)"
      unfolding seed37_five_window_def
      by (simp only: drop_drop add.commute[of i 187] drop_take take_take min_absorb1[OF room])
    show ?thesis using rail_188_physical_entry_covered(1)[OF ix]
      by (simp only: aperture)
  qed
  show ?thesis unfolding rail_coupled_def using prefix windows by simp
qed

ML \<open>
  val checked = @{thms rail_188_physical_prefix rail_188_physical_entry
    rail_188_partition rail_188_physical_entry_covered rail_188_source_coupled_entry};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted cut 188 entry";
\<close>

end
