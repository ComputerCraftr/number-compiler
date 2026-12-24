theory Double_Reverse_Seed196_RUP_Entry
  imports "Double_Reverse_Seed196_Nested_Period.Double_Reverse_Seed196_Nested_Period"
    "Rail_RUP_196_151_Source.Rail_RUP_196_151_Source"
begin

text \<open>At absolute tick 3005 the source uses the far rail in the
  units-first orientation; its 150-digit prefix precedes a ten-digit
  aperture. Phase zero below is relative to that physical anchor.\<close>

definition seed196_rup_aperture :: "nat list" where
  "seed196_rup_aperture = take 10 (drop 150 nested_origin)"

lemma seed196_rup_physical_prefix:
  "take 150 nested_origin = rail_196_151_source_words ! 7"
proof -
  have "take 150 (take 161 nested_origin) = rail_196_151_source_words ! 7"
    by (subst nested_boundaries(1), simp add: decode_b3_list_def decode_b3_def
        rail_196_151_source_words_def)
  then show ?thesis by simp
qed

lemma seed196_rup_aperture_source:
  "seed196_rup_aperture = take 10 (drop 150 (take 161 nested_origin))"
  by (simp add: seed196_rup_aperture_def drop_take)

lemmas seed196_rup_rows = rail_196_151_source_decoded_rows_def rail_decode_rows_def
  rail_196_151_source_rows_def rail_shared_anchor_rows_def rail_196_151_source_entry_def
  rail_196_151_source_anchor_def rail_196_151_source_image_def
  rail_196_151_source_prefix_source_def rail_196_151_source_prefix_target_def

lemma seed196_rup_prefix_row:
  "rail_196_151_source_decoded_rows ! 12 =
    ([take 150 nested_origin], [take 150 nested_origin])"
  by (simp add: seed196_rup_rows seed196_rup_physical_prefix)

lemma seed196_rup_entry_windows:
  "map fst (take 6 rail_196_151_source_decoded_rows) =
    map (\<lambda>i. [take 5 (drop i seed196_rup_aperture)]) [0..<6]"
  by (subst seed196_rup_aperture_source, subst nested_boundaries(1),
      simp add: seed196_rup_rows rail_196_151_source_words_def decode_b3_list_def
        decode_b3_def upt_rec)

theorem seed196_rup_physical_entry_covered:
  assumes "i < 6"
  shows "take 5 (drop i seed196_rup_aperture) \<in>
    set (snd (rail_196_151_source_decoded_rows ! i))"
proof -
  have len: "length rail_196_151_source_decoded_rows = 13"
    by (simp add: seed196_rup_rows)
  have member: "fst (rail_196_151_source_decoded_rows ! i) =
      [take 5 (drop i seed196_rup_aperture)]"
    using arg_cong[OF seed196_rup_entry_windows, of "\<lambda>rows. rows ! i"]
    by (simp add: assms len)
  have bound: "i < length rail_196_151_source_decoded_rows" using len assms by simp
  from rail_196_151_source_words_included[rule_format, OF bound] member show ?thesis by auto
qed

lemma seed196_rup_physical_cut:
  "rail_digit False 151 nested_origin 0 = 7"
proof -
  have digit: "seed196_rup_aperture ! 0 = 7"
    by (subst seed196_rup_aperture_source, subst nested_boundaries(1),
        simp add: decode_b3_list_def decode_b3_def)
  show ?thesis using digit
    by (simp add: seed196_rup_aperture_def rail_digit_def nth_take nth_drop nested_width)
qed

theorem seed196_rup_entry_and_checked_period:
  "rail_digit False 151 nested_origin 0 = 7 \<and>
    (\<forall>k. rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+k+384)) [6,9,1]) (k+384) =
      rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+k)) [6,9,1]) k)"
  using seed196_rup_physical_cut seed196_cut151_period384 by blast

text \<open>The entry and readout agree with the already checked physical
  guard theorem. The extracted return cover is not thereby identified with
  the guard-reaches chain: a future bridge must establish the phase-wise
  prefix feedback and transition relation, including both free inlets.\<close>

ML \<open>
 val checked = @{thms seed196_rup_physical_prefix
   seed196_rup_aperture_source seed196_rup_physical_entry_covered seed196_rup_prefix_row seed196_rup_entry_windows
   seed196_rup_physical_cut seed196_rup_entry_and_checked_period};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
