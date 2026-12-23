theory Double_Reverse_Seed37_Physical_Entry
  imports Double_Reverse_Seed37_Entry_1591.Double_Reverse_Seed37_Entry_1591
begin

text \<open>Finite source entry only. The checkpoint uses the shared chunk
driver; canonicalization follows the existing Seed 196 odd-step bridge.
No phase driver, orbit closure or periodicity follows from this theory.\<close>

lemma seed37_chunk_initial:
  "list_all (\<lambda>b. b < 1000) [73::nat] \<and>
    reflected_pad_equiv (decode_b3_list [73]) [3,7]"
proof -
  have padding: "reflected_pad_equiv ([3,7] @ [0]) [3,7]"
    by (rule reflected_pad_equiv.high) simp
  show ?thesis using padding by (simp add: decode_b3_list_def decode_b3_def)
qed

lemma seed37_odd_strip:
  "reflected_strip (decode_b3_list (rev (m_rev3 0 (chunk_pairs [73] k) []))) =
    reflected_strip ((reflected_physical_word 2 ^^ (Suc (2*k))) [7,3])"
proof -
  have entry: "reflected_pad_equiv
      (decode_b3_list (rev (m_rev3 0 (chunk_pairs [73] k) [])))
      (reflected_me_word 2 (Suc (2*k)) [3,7])"
    using chunk_half_sound[where k=k, OF seed37_chunk_initial[THEN conjunct1]
      seed37_chunk_initial[THEN conjunct2]] by simp
  have d: "reflected_decimal [7,3]" by simp
  have physical: "reflected_pad_equiv (reflected_me_word 2 (Suc (2*k)) [3,7])
      ((reflected_physical_word 2 ^^ (Suc (2*k))) [7,3])"
    using reflected_wave_padding_equiv[where m=2 and t="Suc (2*k)", OF _ d] by simp
  show ?thesis by (rule reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF entry physical]])
qed

lemma seed37_even_edge:
  assumes first: "reflected_strip (decode_b3_list (chunk_pairs [73] k)) = 8 # xs"
  shows "(reflected_physical_word 2 ^^ (2*k)) [7,3] \<noteq> []"
    "last ((reflected_physical_word 2 ^^ (2*k)) [7,3]) = 8"
proof -
  let ?w = "(reflected_physical_word 2 ^^ (2*k)) [7,3]"
  have trim: "reflected_trim_high ?w = ?w"
    by (cases k) (simp_all add: reflected_physical_word_def reflected_trim_high_def)
  have physical: "reflected_pad_equiv (reflected_me_word 2 (2*k) [3,7]) (rev ?w)"
    using reflected_wave_padding_equiv[where m=2 and seed="[7,3]" and t="2*k"] by simp
  note chunk = chunk_pairs_sound[where k=k, OF seed37_chunk_initial[THEN conjunct1]
    seed37_chunk_initial[THEN conjunct2], THEN conjunct2]
  have stripped: "reflected_strip (rev ?w) = 8 # xs"
    using reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF chunk physical]] first by simp
  show "?w \<noteq> []" "last ?w = 8"
    using physical_last_from_strip[OF trim stripped] by auto
qed

lemma seed37_odd_physical_bridge:
  assumes nonempty: "(reflected_physical_word 2 ^^ (2*k)) [7,3] \<noteq> []"
    and edge: "last ((reflected_physical_word 2 ^^ (2*k)) [7,3]) \<noteq> 5"
  shows "(reflected_physical_word 2 ^^ (Suc (2*k))) [7,3] =
    reflected_strip (decode_b3_list (rev (m_rev3 0 (chunk_pairs [73] k) [])))"
proof -
  let ?w = "(reflected_physical_word 2 ^^ (2*k)) [7,3]"
  have trim: "reflected_trim_high ?w = ?w"
    by (cases k) (simp_all add: reflected_physical_word_def reflected_trim_high_def)
  have wave: "reflected_pad_equiv (reflected_me_word 2 (2*k) [3,7]) (rev ?w)"
    using reflected_wave_padding_equiv[where m=2 and t="2*k" and seed="[7,3]"] by simp
  have dec: "reflected_decimal ?w"
    using reflected_readout_pad_decimal[OF wave] by simp
  have edges: "reflected_physical_word 2 ?w \<noteq> [] \<and>
      last (reflected_physical_word 2 ?w) \<noteq> 0 \<and>
      hd (reflected_physical_word 2 ?w) \<noteq> 0"
    by (rule double_nonzero_edges[OF trim nonempty dec edge])
  have canonical: "reflected_strip (reflected_physical_word 2 ?w) = reflected_physical_word 2 ?w"
    by (rule reflected_strip_canonical) (use edges in auto)
  show ?thesis using seed37_odd_strip[of k] canonical by simp
qed

text \<open>The next source fact must be obtained from the retained checked
checkpoint seed37_3181_previous, not from an executable replay.\<close>

lemma seed37_3180_edge_from_checkpoint:
  assumes first: "reflected_strip (decode_b3_list (chunk_pairs [73] 1590)) = 8 # xs"
  shows "(reflected_physical_word 2 ^^ 3180) [7,3] \<noteq> []"
    "last ((reflected_physical_word 2 ^^ 3180) [7,3]) = 8"
  using seed37_even_edge[OF first] by simp_all

lemma seed37_3181_source_from_edge:
  assumes first: "reflected_strip (decode_b3_list (chunk_pairs [73] 1590)) = 8 # xs"
  shows "(reflected_physical_word 2 ^^ 3181) [7,3] =
    reflected_strip (decode_b3_list (rev (m_rev3 0 (chunk_pairs [73] 1590) [])))"
  using seed37_odd_physical_bridge[of 1590]
    seed37_3180_edge_from_checkpoint[OF first] by simp

lemma seed37_3180_blocks:
  "\<exists>xs. chunk_pairs [73] 1590 = 388 # xs @ [487]"
  by (subst seed37_3181_previous,
      rule exI[where x="tl (butlast (chunk_pairs [73] 1590))"],
      simp add: seed37_3181_previous)

lemma seed37_3180_checked_edge:
  "\<exists>xs. reflected_strip (decode_b3_list (chunk_pairs [73] 1590)) = 8 # xs"
proof -
  obtain xs where blocks: "chunk_pairs [73] 1590 = 388 # xs @ [487]"
    using seed37_3180_blocks by blast
  have "reflected_strip (decode_b3_list (chunk_pairs [73] 1590)) =
      8 # (8 # 3 # decode_b3_list xs @ [7,8,4])"
    by (subst blocks, simp add: decode_b3_list_def decode_b3_def reflected_strip_def
      reflected_trim_low_def reflected_trim_high_def)
  then show ?thesis by blast
qed

abbreviation seed37_origin where
  "seed37_origin \<equiv> (reflected_physical_word 2 ^^ 3181) [7,3]"

lemma seed37_3181_canonical:
  "seed37_origin =
    reflected_strip (decode_b3_list (rev (m_rev3 0 (chunk_pairs [73] 1590) [])))"
  using seed37_3180_checked_edge seed37_3181_source_from_edge by blast

lemma seed37_3181_sides:
  assumes split: "m_rev3 0 (chunk_pairs [73] 1590) [] = 1 # front @ (middle @ back) @ [568]"
    and sizes: "length front = 69" "length middle = 457" "length back = 3"
  shows "take 208 (rev seed37_origin) = 1 # rev (decode_b3_list (rev front))"
    and "take 12 seed37_origin = [8,6,5] @ decode_b3_list (rev back)"
proof -
  have row: "seed37_origin = [8,6,5] @ decode_b3_list (rev back) @
    decode_b3_list (rev middle) @ decode_b3_list (rev front) @ [1]"
    by (subst seed37_3181_canonical, subst split,
      simp add: decode_b3_list_def decode_b3_def reflected_strip_def
        reflected_trim_low_def reflected_trim_high_def)
  have back_size: "length (decode_b3_list (rev back)) = 9"
    by (simp add: decode_b3_list_length sizes)
  show "take 208 (rev seed37_origin) = 1 # rev (decode_b3_list (rev front))"
    by (subst row, simp add: take_append decode_b3_list_length sizes)
  show "take 12 seed37_origin = [8,6,5] @ decode_b3_list (rev back)"
    by (subst row, simp add: take_append back_size)
qed

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      val literal = @{thm seed37_1591_half_step}
      val (_, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
      val blocks = HOLogic.dest_list rhs
      fun arg name xs = ((name,0), Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} xs))
      val inst = Drule.infer_instantiate ctxt
        [arg "front" (take 69 (drop 1 blocks)), arg "middle" (take 457 (drop 70 blocks)),
         arg "back" (take 3 (drop 527 blocks))]
      fun discharge th = Thm.implies_elim th
        (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
          (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
      val sides = map (funpow 4 discharge o inst) @{thms seed37_3181_sides}
      val (_, result) = Local_Theory.note ((@{binding seed37_3181_boundaries}, []), sides) lthy
  in result end
\<close>

theorem seed37_3181_aperture:
  "drop 187 (take 208 (rev seed37_origin)) =
    [9,5,7,1,7,8,4,5,3,1,2,1,6,2,7,0,0,4,8,8,9]"
  by (subst seed37_3181_boundaries(1), simp add: decode_b3_list_def decode_b3_def)

ML \<open>
  val checked = @{thms seed37_chunk_initial seed37_odd_strip seed37_even_edge
    seed37_odd_physical_bridge seed37_3180_edge_from_checkpoint seed37_3181_source_from_edge
    seed37_3180_blocks seed37_3180_checked_edge seed37_3181_canonical
    seed37_3181_boundaries seed37_3181_aperture};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted staged seed 37 physical entry";
\<close>
end
