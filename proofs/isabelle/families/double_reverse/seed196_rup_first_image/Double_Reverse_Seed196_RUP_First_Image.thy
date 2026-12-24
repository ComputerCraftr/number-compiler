theory Double_Reverse_Seed196_RUP_First_Image
  imports Double_Reverse_Seed196_RUP_Phase1.Double_Reverse_Seed196_RUP_Phase1
    Double_Reverse_Rail_Five_Join.Double_Reverse_Rail_Five_Join
begin

text \<open>The anchor's physical windows enter the existing local overlap
image for one phase. This does not identify that image with the stored
384-step return image or establish the remaining driver phases.\<close>

lemma seed196_rup_entry_window_absolute:
  assumes "i < 6"
  shows "take 5 (drop i seed196_rup_aperture) =
    seed37_five_window nested_origin (150+i)"
proof -
  have room: "5 \<le> 10-i" using assms by arith
  show ?thesis
    unfolding seed196_rup_aperture_def seed37_five_window_def
    by (simp add: drop_take drop_drop min.absorb1[OF room] add.assoc add.commute)
qed

lemma seed196_rup_anchor_window:
  assumes "i < 6"
  shows "seed37_five_window nested_origin (150+i) \<in>
    set (snd (rail_196_151_source_decoded_rows ! i))"
  using seed196_rup_physical_entry_covered[OF assms]
    seed196_rup_entry_window_absolute[OF assms] by simp

lemma seed196_rup_first_joined_image:
  assumes ix: "i < 5"
  shows "take 5 (drop (150+i) (rev (reflected_physical_word 2 nested_origin))) \<in>
    set (rail_five_pair_list 2
      (snd (rail_196_151_source_decoded_rows ! i))
      (snd (rail_196_151_source_decoded_rows ! Suc i)))"
proof -
  let ?u = "seed37_five_window nested_origin (150+i)"
  let ?v = "seed37_five_window nested_origin (Suc (150+i))"
  have i6: "i < 6" and j6: "Suc i < 6" using ix by arith+
  have left: "?u \<in> set (snd (rail_196_151_source_decoded_rows ! i))"
    by (rule seed196_rup_anchor_window[OF i6])
  have right: "?v \<in> set (snd (rail_196_151_source_decoded_rows ! Suc i))"
    using seed196_rup_anchor_window[OF j6] by (simp only: add_Suc_right)
  have overlap: "tl ?u = take 4 ?v"
    by (rule rail_five_windows_overlap)
  have image: "aperture_row ?u (?v ! 4) True \<in>
      set (rail_five_pair_list 2
        (snd (rail_196_151_source_decoded_rows ! i))
        (snd (rail_196_151_source_decoded_rows ! Suc i)))"
    using rail_five_pair_transfer[OF left right overlap, of 2] by simp
  show ?thesis using seed196_3005_joined_windows[OF ix] image
    unfolding seed37_five_window_def by simp
qed

lemma seed196_rup_first_exterior_image:
  "take 5 (drop 155 (rev (reflected_physical_word 2 nested_origin))) \<in>
    set (concat (map (\<lambda>u. [aperture_row u 0 True, aperture_row u 5 True])
      (snd (rail_196_151_source_decoded_rows ! 5))))"
proof -
  have source: "take 5 (drop 155 nested_origin) \<in>
      set (snd (rail_196_151_source_decoded_rows ! 5))"
    using seed196_rup_anchor_window[of 5] by (simp add: seed37_five_window_def)
  show ?thesis using seed196_3005_free_window source by auto
qed

theorem seed196_rup_first_physical_image:
  "take 150 (rev (reflected_physical_word 2 nested_origin)) =
     aperture_row (take 150 nested_origin) 5 True \<and>
   rail_196_151_source_decoded_rows ! 12 =
     ([take 150 nested_origin], [take 150 nested_origin]) \<and>
   (\<forall>i<5. take 5 (drop (150+i) (rev (reflected_physical_word 2 nested_origin))) \<in>
     set (rail_five_pair_list 2 (snd (rail_196_151_source_decoded_rows ! i))
       (snd (rail_196_151_source_decoded_rows ! Suc i)))) \<and>
   take 5 (drop 155 (rev (reflected_physical_word 2 nested_origin))) \<in>
     set (concat (map (\<lambda>u. [aperture_row u 0 True, aperture_row u 5 True])
       (snd (rail_196_151_source_decoded_rows ! 5))))"
  using seed196_3005_prefix_inlet seed196_rup_prefix_row
    seed196_rup_first_joined_image seed196_rup_first_exterior_image by blast

ML \<open>
  val checked = @{thms seed196_rup_entry_window_absolute seed196_rup_anchor_window
    seed196_rup_first_joined_image seed196_rup_first_exterior_image
    seed196_rup_first_physical_image};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted first physical cover image";
\<close>

end
