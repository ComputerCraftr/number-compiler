theory Double_Reverse_Seed1_Sharpness
  imports Double_Reverse_Seed1_Slices.Double_Reverse_Seed1_Slices
begin

lemma physical_last_from_strip:
  assumes trim: "reflected_trim_high w = w"
    and stripped: "reflected_strip (rev w) = d # ds"
  shows "w \<noteq> []" "last w = d"
proof -
  have ne: "w \<noteq> []" using stripped
    by (auto simp: reflected_strip_def reflected_trim_high_def reflected_trim_low_def)
  have nz: "last w > 0" by (rule trim_high_last_pos[OF trim ne])
  have low: "reflected_trim_low w \<noteq> []"
    using stripped by (cases "dropWhile ((=) 0) w") (auto simp: reflected_strip_def reflected_trim_high_def reflected_trim_low_def)
  have h: "hd (rev (reflected_trim_low w)) = last w"
    by (simp add: hd_rev low reflected_trim_low_last[OF low])
  have eq: "reflected_trim_high (rev w) = rev (reflected_trim_low w)"
    by (simp add: reflected_trim_high_def reflected_trim_low_def)
  have rg: "reflected_trim_low (rev (reflected_trim_low w)) = rev (reflected_trim_low w)"
    using low h nz by (cases "rev (reflected_trim_low w)") (auto simp: reflected_trim_low_def)
  have "hd (reflected_strip (rev w)) = last w"
    unfolding reflected_strip_def by (simp only: eq rg h)
  then show "last w = d" using stripped by simp
  show "w \<noteq> []" by (rule ne)
qed

lemma show_tick: "(2222::nat) = Suc 2221" by simp
lemma show_odd: "(2223::nat) = Suc 2222" by simp

lemma seed1_preceding_edge:
  "last ((reflected_physical_word 2 ^^ 2222) [1]) = 4" "((reflected_physical_word 2 ^^ 2222) [1]) \<noteq> []"
proof -
  let ?w = "(reflected_physical_word 2 ^^ 2222) [1]"
  have split: "\<exists>xs. seed1_pair_blocks 1111 = 494 # xs @ [2]"
    by (subst seed1_tick_2222_literal, rule exI[where x="take 369 (tl (seed1_pair_blocks 1111))"],
      simp add: seed1_tick_2222_literal)
  then obtain xs where eq: "seed1_pair_blocks 1111 = 494 # xs @ [2]" by blast
  have digits: "reflected_strip (decode_b3_list (seed1_pair_blocks 1111)) =
      4 # 9 # 4 # decode_b3_list xs @ [2]"
    by (simp add: eq decode_b3_list_def decode_b3_def reflected_strip_def
        reflected_trim_low_def reflected_trim_high_def)
  have p: "reflected_pad_equiv (decode_b3_list (seed1_pair_blocks 1111))
      (reflected_me_word 2 2222 [1])"
    using seed1_pair_blocks_sound[of 1111] by simp
  have q: "reflected_pad_equiv (reflected_me_word 2 2222 [1]) (rev ?w)"
    using reflected_wave_padding_equiv[where m=2 and seed="[1]" and t=2222] by simp
  have stripped: "reflected_strip (rev ?w) = 4 # 9 # 4 # decode_b3_list xs @ [2]"
    using reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF p q]] digits by simp
  have trim: "reflected_trim_high ?w = ?w"
    by (simp only: show_tick funpow.simps comp_apply, simp add: reflected_physical_word_def reflected_trim_high_def)
  show "last ?w = 4" "?w \<noteq> []" using physical_last_from_strip[OF trim stripped] by auto
qed

lemma seed1_half_physical:
  "(reflected_physical_word 2 ^^ 2223) [1] =
   reflected_strip (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))"
proof -
  let ?w = "(reflected_physical_word 2 ^^ 2222) [1]"
  have trim: "reflected_trim_high ?w = ?w"
    by (simp only: show_tick funpow.simps comp_apply, simp add: reflected_physical_word_def reflected_trim_high_def)
  have d: "reflected_decimal ?w"
    using reflected_wave_padding_equiv[where m=2 and seed="[1]" and t=2222, THEN reflected_readout_pad_decimal]
    by (simp add: list_all_iff)
  have ne: "?w \<noteq> []"
    by (rule seed1_preceding_edge(2))
  have edges: "reflected_physical_word 2 ?w \<noteq> [] \<and> last (reflected_physical_word 2 ?w) \<noteq> 0
      \<and> hd (reflected_physical_word 2 ?w) \<noteq> 0"
    by (rule double_nonzero_edges[OF trim ne d]) (simp only: seed1_preceding_edge(1); simp)
  have strip: "reflected_strip ((reflected_physical_word 2 ^^ 2223) [1]) =
      (reflected_physical_word 2 ^^ 2223) [1]"
    using reflected_strip_canonical[of "reflected_physical_word 2 ?w"] edges
    by (simp only: show_odd funpow.simps comp_apply) blast
  show ?thesis by (rule trans[OF strip[symmetric] seed1_physical_entry_from_endpoints(1)[OF seed1_odd_strip_endpoints[THEN conjunct1] seed1_odd_strip_endpoints[THEN conjunct2]]])
qed

lemma half_edge_index:
  assumes split: "m_rev3 0 (seed1_pair_blocks 1111) [] = 4 # middle @ 237 # front @ [988]"
    and len: "length front = 35"
  shows "((reflected_physical_word 2 ^^ 2223) [1]) ! 108 = 7"
proof -
  have edge: "(reflected_physical_word 2 ^^ 2223) [1] =
      [8,8,9] @ decode_b3_list (rev front) @ [7,3,2] @ decode_b3_list (rev middle) @ [4]"
    by (subst seed1_half_physical, simp add: split decode_b3_list_def decode_b3_def
          reflected_strip_def reflected_trim_high_def reflected_trim_low_def)
  show ?thesis by (subst edge, simp add: nth_append decode_b3_list_length len)
qed

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      val literal = @{thm seed1_tick_2223_half_step}
      val (_, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
      val blocks = HOLogic.dest_list rhs
      val front = take 35 (drop 335 blocks)
      val middle = take 333 (drop 1 blocks)
      fun arg name xs = ((name,0), Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} xs))
      val goal = Drule.infer_instantiate ctxt [arg "front" front, arg "middle" middle]
        @{thm half_edge_index}
      fun discharge th = Thm.implies_elim th
        (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
          (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
      val fact = discharge (discharge goal)
      val (_, result) = Local_Theory.note ((@{binding seed1_cut109_previous}, []), [fact]) lthy
  in result end
\<close>

ML \<open>
  val checked = @{thms seed1_cut109_previous};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then () else error "Untrusted predecessor";
\<close>
end
