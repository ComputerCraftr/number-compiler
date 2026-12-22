theory Double_Reverse_Seed1_Entry
  imports Double_Reverse_Cut_Guards.Double_Reverse_Chunk_Driver
begin

text \<open>The literal entry is derived by kernel inference over tracked block rules.\<close>
local_setup \<open>Chunk_Entry.run [1] 1112 "seed1_tick_2224" [(1112,"seed1_tick_2223_half_step")]\<close>

lemmas seed1_tick_2222_literal = seed1_tick_2223_half_step_previous
abbreviation seed1_pair_blocks where "seed1_pair_blocks \<equiv> chunk_pairs [1]"

lemma seed1_pair_blocks_sound:
  "list_all (\<lambda>b. b < 1000) (seed1_pair_blocks k) \<and>
   reflected_pad_equiv (decode_b3_list (seed1_pair_blocks k))
     (reflected_me_word 2 (2 * k) [1])"
  by (rule chunk_pairs_sound[OF pad_init_one[THEN conjunct1]]) (use pad_init_one in simp)

lemma seed1_tick_2224_entry:
  "list_all (\<lambda>b. b < 1000) (seed1_pair_blocks 1112) \<and>
   reflected_pad_equiv (decode_b3_list (seed1_pair_blocks 1112))
     (reflected_me_word 2 2224 [1])"
  using seed1_pair_blocks_sound[of 1112] by simp

lemma seed1_tick_2223_semantic_entry:
  "list_all (\<lambda>b. b < 1000)
      (m_rev3 0 (seed1_pair_blocks 1111) []) \<and>
    reflected_pad_equiv
      (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))
      (reflected_me_word 2 2223 [1])"
  using pad_even_step[OF seed1_pair_blocks_sound[of 1111] _ refl] by simp

lemma seed1_physical_entry_from_endpoints:
  assumes ne: "reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) []))) \<noteq> []"
    and endpoint: "last (reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))) \<noteq> 5"
  shows "reflected_strip ((reflected_physical_word 2 ^^ 2223) [1]) =
      reflected_strip (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))"
    and "rev ((reflected_physical_word 2 ^^ 2224) [1]) =
      reflected_strip (decode_b3_list (seed1_pair_blocks 1112))"
proof -
  have q: "reflected_pad_equiv
      (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))
      (reflected_me_word 2 (Suc (2 * 1111)) [1])"
    using seed1_tick_2223_semantic_entry by simp
  have p: "reflected_pad_equiv (decode_b3_list (seed1_pair_blocks 1112))
      (reflected_me_word 2 (2 * Suc 1111) [1])"
    using seed1_tick_2224_entry by simp
  show "reflected_strip ((reflected_physical_word 2 ^^ 2223) [1]) =
      reflected_strip (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))"
    using anchor_from_pad_equiv(1)[OF q p ne endpoint] by simp
  show "rev ((reflected_physical_word 2 ^^ 2224) [1]) =
      reflected_strip (decode_b3_list (seed1_pair_blocks 1112))"
    using anchor_from_pad_equiv(2)[OF q p ne endpoint] by simp
qed

lemma strip_tail_four:
  "reflected_strip (xs @ [4, 0, 0]) \<noteq> [] \<and>
   last (reflected_strip (xs @ [4, 0, 0])) = 4"
proof -
  have high: "reflected_trim_high (xs @ [4, 0, 0]) = xs @ [4]"
    by (simp add: reflected_trim_high_def)
  have ne: "reflected_trim_low (xs @ [4]) \<noteq> []"
    by (auto simp: reflected_trim_low_def dropWhile_eq_Nil_conv)
  show ?thesis using ne reflected_trim_low_last[OF ne]
    by (simp add: reflected_strip_def high)
qed

lemma seed1_odd_strip_endpoints:
  "reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) []))) \<noteq> [] \<and>
   last (reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))) \<noteq> 5"
proof -
  have shape: "\<exists>rest. m_rev3 0 (seed1_pair_blocks 1111) [] = 4 # rest"
    by (subst seed1_tick_2223_half_step, rule exI, rule refl)
  then obtain rest where eq: "m_rev3 0 (seed1_pair_blocks 1111) [] = 4 # rest" by blast
  have decoded: "decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])) =
      decode_b3_list (rev rest) @ [4, 0, 0]"
    by (subst eq, simp add: decode_b3_list_append decode_b3_list_def decode_b3_def)
  show ?thesis using strip_tail_four[of "decode_b3_list (rev rest)"]
    by (simp only: decoded; auto)
qed

corollary seed1_physical_entry:
  "rev ((reflected_physical_word 2 ^^ 2224) [1]) =
      reflected_strip (decode_b3_list (seed1_pair_blocks 1112))"
  using seed1_physical_entry_from_endpoints(2) seed1_odd_strip_endpoints by blast

ML \<open>
  val checked = @{thms seed1_pair_blocks_sound seed1_tick_2224_entry seed1_tick_2222_literal seed1_tick_2224_literal seed1_tick_2223_half_step
    seed1_tick_2223_semantic_entry seed1_physical_entry_from_endpoints
    strip_tail_four seed1_odd_strip_endpoints seed1_physical_entry};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Seed entry theorem depends on an oracle or skipped proof";
\<close>

end
