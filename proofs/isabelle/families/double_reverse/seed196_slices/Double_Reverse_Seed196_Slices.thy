theory Double_Reverse_Seed196_Slices
  imports Double_Reverse_Cut_Guards.Double_Reverse_Chunk_Driver
begin

lemma seed196_odd_strip:
  "reflected_strip (decode_b3_list (rev (m_rev3 0 (chunk_pairs [691] k) []))) =
    reflected_strip ((reflected_physical_word 2 ^^ (Suc (2*k))) [6,9,1])"
proof -
  have entry: "reflected_pad_equiv
      (decode_b3_list (rev (m_rev3 0 (chunk_pairs [691] k) [])))
      (reflected_me_word 2 (Suc (2*k)) [1,9,6])"
    using chunk_half_sound[where k=k, OF seed196_initial[THEN conjunct1]
      seed196_initial[THEN conjunct2]] by simp
  have d: "reflected_decimal [6,9,1]" by simp
  have w: "reflected_pad_equiv (reflected_me_word 2 (Suc (2*k)) [1,9,6])
      ((reflected_physical_word 2 ^^ (Suc (2*k))) [6,9,1])"
    using reflected_wave_padding_equiv[where m=2 and t="Suc (2*k)", OF _ d] by simp
  show ?thesis by (rule reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF entry w]])
qed

lemma seed196_odd_physical_bridge:
  assumes nonempty: "(reflected_physical_word 2 ^^ (2*k)) [6,9,1] \<noteq> []"
    and edge: "last ((reflected_physical_word 2 ^^ (2*k)) [6,9,1]) \<noteq> 5"
  shows "(reflected_physical_word 2 ^^ (Suc (2*k))) [6,9,1] =
    reflected_strip (decode_b3_list (rev (m_rev3 0 (chunk_pairs [691] k) [])))"
proof -
  let ?w = "(reflected_physical_word 2 ^^ (2*k)) [6,9,1]"
  have trim: "reflected_trim_high ?w = ?w"
  proof (cases k)
    case 0 then show ?thesis by (simp add: reflected_trim_high_def)
  next
    case (Suc j)
    then show ?thesis by (simp add: reflected_physical_word_def reflected_trim_high_def)
  qed
  have d: "reflected_decimal [6,9,1]" by simp
  have wave: "reflected_pad_equiv (reflected_me_word 2 (2*k) [1,9,6]) (rev ?w)"
    using reflected_wave_padding_equiv[where m=2 and t="2*k", OF _ d] by simp
  have dec: "reflected_decimal ?w"
    using reflected_readout_pad_decimal[OF wave] by simp
  have edges: "reflected_physical_word 2 ?w \<noteq> [] \<and>
      last (reflected_physical_word 2 ?w) \<noteq> 0 \<and>
      hd (reflected_physical_word 2 ?w) \<noteq> 0"
    by (rule double_nonzero_edges[OF trim nonempty dec edge])
  have canonical: "reflected_strip (reflected_physical_word 2 ?w) = reflected_physical_word 2 ?w"
    by (rule reflected_strip_canonical) (use edges in auto)
  show ?thesis using seed196_odd_strip[of k] canonical by simp
qed

lemma even_edge_196:
  assumes first: "reflected_strip (decode_b3_list (chunk_pairs [691] k)) = 1 # xs"
  shows "(reflected_physical_word 2 ^^ (2*k)) [6,9,1] \<noteq> []"
    "last ((reflected_physical_word 2 ^^ (2*k)) [6,9,1]) \<noteq> 5"
proof -
  let ?w = "(reflected_physical_word 2 ^^ (2*k)) [6,9,1]"
  have trim: "reflected_trim_high ?w = ?w"
    by (cases k) (simp_all add: reflected_physical_word_def reflected_trim_high_def)
  have q: "reflected_pad_equiv (reflected_me_word 2 (2*k) [1,9,6]) (rev ?w)"
    using reflected_wave_padding_equiv[where m=2 and seed="[6,9,1]" and t="2*k"] by simp
  note p = chunk_pairs_sound[where k=k, OF seed196_initial[THEN conjunct1] seed196_initial[THEN conjunct2], THEN conjunct2]
  have stripped: "reflected_strip (rev ?w) = 1 # xs"
    using reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF p q]] first by simp
  show "?w \<noteq> []" "last ?w \<noteq> 5"
    using physical_last_from_strip[OF trim stripped] by auto
qed

ML \<open>
  val checked = @{thms seed196_odd_strip seed196_odd_physical_bridge even_edge_196};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed196_Slices facts";
\<close>
end
