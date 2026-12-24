theory Double_Reverse_Seed196_RUP_Entry
  imports "Double_Reverse_Seed196_Nested_Period.Double_Reverse_Seed196_Nested_Period"
    "Rail_RUP_196_151_Source.Rail_RUP_196_151_Source"
begin

text \<open>At absolute tick 3005 the source uses the far rail in the
  units-first orientation; its 150-digit prefix precedes a ten-digit
  aperture. Phase zero below is relative to that physical anchor.\<close>

definition seed196_rup_aperture :: "nat list" where
  "seed196_rup_aperture = take 10 (drop 150 nested_origin)"

lemma seed196_rup_anchor_160:
  "take 160 nested_origin = rail_196_151_source_words ! 7 @ [7,9,3,2,1,3,5,5,3,5]"
proof -
  have "take 160 (take 161 nested_origin) =
      rail_196_151_source_words ! 7 @ [7,9,3,2,1,3,5,5,3,5]"
    by (simp add: nested_boundaries(1) decode_b3_list_def decode_b3_def
        rail_196_151_source_words_def)
  then show ?thesis by simp
qed

lemma seed196_rup_physical_prefix:
  "take 150 nested_origin = rail_196_151_source_words ! 7"
proof -
  have eq: "take 150 (take 160 nested_origin) =
      take 150 (rail_196_151_source_words ! 7 @ [7,9,3,2,1,3,5,5,3,5])"
    by (rule arg_cong[OF seed196_rup_anchor_160])
  show ?thesis using eq by (simp add: rail_196_151_source_words_def)
qed

lemma seed196_rup_aperture_literal:
  "seed196_rup_aperture = [7,9,3,2,1,3,5,5,3,5]"
proof -
  have eq: "drop 150 (take 160 nested_origin) =
      drop 150 (rail_196_151_source_words ! 7 @ [7,9,3,2,1,3,5,5,3,5])"
    by (rule arg_cong[OF seed196_rup_anchor_160])
  show ?thesis using eq by (simp add: seed196_rup_aperture_def drop_take rail_196_151_source_words_def)
qed

lemma seed196_rup_prefix_row:
  "rail_196_151_source_decoded_rows ! 12 =
    ([take 150 nested_origin], [take 150 nested_origin])"
  by (simp add: rail_196_151_source_decoded_rows_def rail_decode_rows_def
      rail_196_151_source_rows_def rail_196_151_source_words_def seed196_rup_physical_prefix)

lemma seed196_rup_entry_windows:
  "map fst (take 6 rail_196_151_source_decoded_rows) =
    map (\<lambda>i. [take 5 (drop i seed196_rup_aperture)]) [0..<6]"
  by (simp add: rail_196_151_source_decoded_rows_def rail_decode_rows_def
      rail_196_151_source_rows_def rail_196_151_source_words_def seed196_rup_aperture_literal)

lemma seed196_rup_physical_cut:
  "rail_digit False 151 nested_origin 0 = 7"
proof -
  have digit: "seed196_rup_aperture ! 0 = 7" by (simp add: seed196_rup_aperture_literal)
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
 val checked = @{thms seed196_rup_anchor_160 seed196_rup_physical_prefix
   seed196_rup_aperture_literal seed196_rup_prefix_row seed196_rup_entry_windows
   seed196_rup_physical_cut seed196_rup_entry_and_checked_period};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
