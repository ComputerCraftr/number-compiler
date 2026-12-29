theory Double_Reverse_Seed97_Chunk_Source
  imports Double_Reverse_Seed97_Width.Double_Reverse_Seed97_Width
    Double_Reverse_Rail_Strip.Double_Reverse_Rail_Strip
begin

text \<open>The even physical source is related to the checked generic chunk
  iterator, rather than to a retained literal occurrence or an assumed
  boundary.  The stripped identity alone does not authorize a cut in the
  unstripped physical word.\<close>

lemma seed97_chunk_initial:
  "list_all (\<lambda>b. b < 1000) [79::nat] \<and>
    reflected_pad_equiv (decode_b3_list [79]) [9,7]"
proof -
  have padding: "reflected_pad_equiv ([9,7] @ [0]) [9,7]"
    by (rule reflected_pad_equiv.high) simp
  show ?thesis using padding by (simp add: decode_b3_list_def decode_b3_def)
qed

lemma seed97_even_chunk_stripped:
  "reflected_strip (rev (seed97_tick (2*k))) =
    reflected_strip (decode_b3_list (chunk_pairs [79] k))"
proof -
  have d: "reflected_decimal [7::nat,9]" by simp
  have wave: "reflected_pad_equiv (reflected_me_word 2 (2*k) [9,7])
      (rev ((reflected_physical_word 2 ^^ (2*k)) [7,9]))"
    using reflected_wave_padding_equiv[where m=2 and t="2*k", OF _ d] by simp
  have chunks: "reflected_pad_equiv (decode_b3_list (chunk_pairs [79] k))
      (reflected_me_word 2 (2*k) [9,7])"
    using chunk_pairs_sound[where k=k, OF seed97_chunk_initial[THEN conjunct1]
      seed97_chunk_initial[THEN conjunct2]] by simp
  show ?thesis using reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF chunks wave]]
    by (simp add: seed97_tick_def)
qed

lemma seed97_tick_3450_width: "length (seed97_tick 3450) = 1728"
  using seed97_width_four_phase(4)[of 861] by simp

lemma seed97_width_guard_state:
  "let wt = (reflected_physical_word 2 ^^ k) [2,4,1,4]; b = k mod 4 in
    reflected_decimal wt \<and> wt \<noteq> [] \<and>
    length wt = length [2::nat,4,1,4] + (\<Sum>j<k. seed97_width_birth (j mod 4)) \<and>
    guard_admits (if even b = False then rev wt else wt) (seed97_width_near b) \<and>
    guard_admits (if even b = False then wt else rev wt) (seed97_width_far b) \<and>
    rail_digit False 1 wt k = seed97_width_read b"
  proof (rule guard_cycle_sound[where period=4 and cut=1 and complementary=False])
    show "0 < (4::nat)" "even (4::nat)" "0 < (1::nat)" by simp_all
    show "reflected_decimal [2,4,1,4]" "[2,4,1,4] \<noteq> []" by simp_all
    show "guard_admits (if False then rev [2,4,1,4] else [2,4,1,4]) (seed97_width_near 0)"
      by (simp add: seed97_width_near_def guard_admits_def word_triple_def t_pack_def)
    show "guard_admits (if False then [2,4,1,4] else rev [2,4,1,4]) (seed97_width_far 0)"
      by (simp add: seed97_width_far_def guard_admits_def word_triple_def t_pack_def)
  next
    fix b :: nat assume b: "b < 4"
    show "if even b = False then guard_ng_sound (seed97_width_near b) (seed97_width_near (Suc b))
      else guard_gr_sound (seed97_width_birth b) (seed97_width_near b) (seed97_width_near (Suc b))"
      using seed97_width_guard_phases(1)[OF b] by simp
  next
    fix b :: nat assume b: "b < 4"
    show "if even b = False then guard_gr_sound (seed97_width_birth b) (seed97_width_far b) (seed97_width_far (Suc b))
      else guard_ng_sound (seed97_width_far b) (seed97_width_far (Suc b))"
      using seed97_width_guard_phases(2)[OF b] by simp
  next
    show "guard_subset (seed97_width_near 4) (seed97_width_near 0)"
      by (simp add: seed97_width_near_def guard_subset_def)
  next
    show "guard_subset (seed97_width_far 4) (seed97_width_far 0)"
      by (simp add: seed97_width_far_def guard_subset_def)
  next
    fix b :: nat assume b: "b < 4"
    show "guard_reads_digit (seed97_width_near b) (1 - 1) (seed97_width_read b)"
      using seed97_width_guard_phases(3)[OF b] by simp
  qed

lemma seed97_phase_three_edges:
  assumes phase: "k mod 4 = 3"
  shows "reflected_strip (rev (seed97_tick (k+3))) = rev (seed97_tick (k+3))"
proof -
  let ?w = "(reflected_physical_word 2 ^^ k) [2,4,1,4]"
  have odd: "odd k" using even_mod_even[of 4 k] phase by simp
  have facts: "reflected_decimal ?w \<and> ?w \<noteq> [] \<and>
      guard_admits ?w (seed97_width_far 3) \<and> rev ?w ! 0 = 1"
    using seed97_width_guard_state[of k] phase odd
    by (simp add: Let_def rail_digit_def seed97_width_read_def)
  have dec: "reflected_decimal ?w" and ne: "?w \<noteq> []"
    and far: "guard_admits ?w (seed97_width_far 3)"
    and near: "rev ?w ! 0 = 1" using facts by simp_all
  have len: "0 + 2 < length ?w" using far
    by (simp add: guard_admits_def seed97_width_far_def)
  have row: "word_triple ?w 0 \<in> set (seed97_width_far 3 ! 0)"
    using far unfolding guard_admits_def by (simp add: seed97_width_far_def)
  have high: "t_d0 (word_triple ?w 0) = 2"
    using row by (auto simp: seed97_width_far_def t_d0_def)
  have first: "?w ! 0 = 2"
    using high word_triple_unpack(2)[OF dec_nth3(1)[OF dec len]
      dec_nth3(2)[OF dec len] dec_nth3(3)[OF dec len]]
    unfolding word_triple_def by simp
  have rn: "rev ?w \<noteq> []" using ne by simp
  have front: "hd (rev ?w) = 1" using near by (simp only: hd_conv_nth[OF rn])
  have rear_edge: "last (rev ?w) = 2"
    by (simp only: last_rev hd_conv_nth[OF ne] first)
  show ?thesis unfolding seed97_tick_after_three
  proof (rule reflected_strip_canonical[OF rn])
    show "hd (rev ?w) \<noteq> 0" unfolding front by simp
    show "last (rev ?w) \<noteq> 0" unfolding rear_edge by simp
  qed
qed

lemma seed97_3450_physical:
  "rev (seed97_tick 3450) = reflected_strip (decode_b3_list (chunk_pairs [79] 1725))"
  using seed97_phase_three_edges[of 3447] seed97_even_chunk_stripped[of 1725] by simp

lemma seed97_3450_physical_cut:
  "take 156 (rev (seed97_tick 3450)) =
    take 156 (reflected_strip (decode_b3_list (chunk_pairs [79] 1725)))"
  "take 5 (drop (156+i) (rev (seed97_tick 3450))) =
    take 5 (drop (156+i) (reflected_strip (decode_b3_list (chunk_pairs [79] 1725))))"
  by (simp_all only: seed97_3450_physical)

ML \<open>
  val checked = @{thms seed97_width_guard_state seed97_chunk_initial seed97_even_chunk_stripped
    seed97_tick_3450_width seed97_3450_physical seed97_3450_physical_cut};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 97 chunk source";
\<close>

end
