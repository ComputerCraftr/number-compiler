theory Double_Reverse_Seed12_RUP_Windows
  imports Double_Reverse_Seed12_Readout.Double_Reverse_Seed12_Readout
    Double_Reverse_Seed12_RUP_Entry.Double_Reverse_Seed12_RUP_Entry
    Double_Reverse_Rail_Guard_Projection.Double_Reverse_Rail_Guard_Projection
begin

text \<open>The complementary face starts at the most significant digit.
Take the terminal image before widening, using the two admissions already
checked for the physical cut. No intermediate phase table is used.\<close>

abbreviation rail_108_face where
  "rail_108_face k \<equiv> rev ((reflected_physical_word 2 ^^ (1576+k*576)) [2,1])"

lemma rail_108_guard_image:
  assumes chain: "guard_reaches 576 True 108 g f h j bs rs"
    and near: "guard_subset h g" and far: "guard_subset j f"
    and an: "guard_admits (take 121 (rev anchor_word)) g"
    and af: "guard_admits (take 12 anchor_word) f"
    and projected: "rail_guard_projection 107 10 rail_12_108_source_decoded_rows g h"
    and ix: "i < 10"
  shows "take 5 (drop (107+i) (rail_108_face (Suc k)))
    \<in> set (fst (rail_12_108_source_decoded_rows ! (10+i)))"
proof -
  have pos: "0 < (576::nat)" and par: "even (576::nat)" by simp_all
  have n: "guard_admits (rail_face True anchor_word) g" using admit_from_take[OF an] by simp
  have r: "guard_admits (if True then anchor_word else rev anchor_word) f"
    using admit_from_take[OF af] by simp
  note terminal = rail_terminal_guard[OF chain near far anchor_decimal anchor_ne n r pos par, of k]
  show ?thesis using rail_guard_return_image[OF terminal projected ix]
    by (simp only: add.commute[of 1576 "Suc k * 576"] funpow_add comp_apply if_True)
qed

local_setup \<open>
  bind_rail_guard_rows @{binding rail_108_guard_rows} @{binding rail_108_return_image}
    @{thms seed12_rup_rows rail_12_108_source_words_def}
    (@{thm rail_108_guard_image} OF
      [@{thm rail_108_guard_inputs(1)}, @{thm cut108_near_closes},
       @{thm cut108_far_closes}, @{thm rail_108_guard_inputs(2)}, @{thm rail_108_guard_inputs(3)}])
\<close>

theorem rail_108_all_laps:
  assumes ix: "i < 10"
  shows "take 5 (drop (107+i) (rail_108_face k))
    \<in> set (snd (rail_12_108_source_decoded_rows ! i))"
proof -
  have room: "5 \<le> 121 - 107 - i" using ix by arith
  have aperture: "take 5 (drop i (drop 107 (take 121 (rev seed12_origin)))) =
    take 5 (drop (107+i) (rev seed12_origin))"
    by (simp only: drop_drop add.commute[of i 107] drop_take take_take min_absorb1[OF room])
  have entry: "take 5 (drop (107+i) (rail_face True anchor_word)) \<in>
      set (snd (rail_12_108_source_decoded_rows ! i))"
    using seed12_rup_physical_entry_covered[OF ix] by (simp only: aperture if_True)
  note near = admit_from_take[OF rail_108_guard_inputs(2)]
  note far = admit_from_take[OF rail_108_guard_inputs(3)]
  have pos: "0 < (576::nat)" and parity: "even (576::nat)" by simp_all
  note general = rail_checked_miter_physical_laps[
    where side=True and k=k and db=rail_12_108_db and compact_db=rail_12_108_small_db
      and blocks=rail_12_108_blocks
      and bits=rail_12_108_source_bits and idrows=rail_12_108_source_rows
      and words=rail_12_108_source_words and rows=rail_12_108_source_decoded_rows,
    unfolded if_True, OF rail_12_108_full_blocks rail_12_108_selected_blocks
      rail_12_108_small_refutation rail_12_108_source_nonempty_list
      rail_12_108_source_indices_valid rail_12_108_source_miter_eq
      rail_12_108_source_decoded_rows_def rail_108_guard_inputs(1)
      cut108_near_closes cut108_far_closes anchor_decimal anchor_ne near far pos parity
      rail_108_guard_rows ix entry[unfolded if_True]]
  show ?thesis using general
    by (simp only: add.commute[of 1576 "k * 576"] funpow_add comp_apply if_True)
qed

ML \<open>
  val checked = @{thms rail_108_guard_rows rail_108_return_image rail_108_all_laps};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted complementary rail projection";
\<close>

end
