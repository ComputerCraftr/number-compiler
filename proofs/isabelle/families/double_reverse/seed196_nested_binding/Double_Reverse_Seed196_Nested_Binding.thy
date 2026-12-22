theory Double_Reverse_Seed196_Nested_Binding
  imports Double_Reverse_Seed196_Slices.Double_Reverse_Seed196_Slices
    Double_Reverse_Seed196_Nested_Guard.Double_Reverse_Seed196_Nested_Guard
begin

lemma seed196_pre3004:
  "(reflected_physical_word 2 ^^ 3004) [6,9,1] \<noteq> [] \<and>
    last ((reflected_physical_word 2 ^^ 3004) [6,9,1]) \<noteq> 5"
proof -
  obtain xs where eq: "chunk_pairs [691] 1502 = 771 # xs @ [883]"
    by (rule that[of "take 498 (tl (chunk_pairs [691] 1502))"],
      simp add: seed196_tick_3005_half_step_previous)
  have digits: "reflected_strip (decode_b3_list (chunk_pairs [691] 1502)) =
      1 # 7 # 7 # decode_b3_list xs @ [3,8,8]"
    by (simp add: eq decode_b3_list_def decode_b3_def reflected_strip_def
        reflected_trim_low_def reflected_trim_high_def)
  show ?thesis using even_edge_196[OF digits] by simp
qed

abbreviation nested_origin where
  "nested_origin \<equiv> (reflected_physical_word 2 ^^ 3005) [6,9,1]"

lemma nested_origin_literal:
  "nested_origin = reflected_strip (decode_b3_list (rev (m_rev3 0 (chunk_pairs [691] 1502) [])))"
  using seed196_odd_physical_bridge[of 1502] seed196_pre3004 by simp

lemma nested_origin_edges:
  assumes split: "m_rev3 0 (chunk_pairs [691] 1502) [] = 1 # front @ (middle @ back) @ [542]"
    and sizes: "length front = 4" "length middle = 440" "length back = 55"
  shows "take 161 nested_origin = [2,4,5] @ take 158 (decode_b3_list (rev back))"
    and "take 12 (rev nested_origin) = [1] @ take 11 (rev (decode_b3_list (rev front)))"
    and "length nested_origin = 1501"
proof -
  have row: "nested_origin = [2,4,5] @ decode_b3_list (rev back) @
      decode_b3_list (rev middle) @ decode_b3_list (rev front) @ [1]"
    by (subst nested_origin_literal, simp add: split decode_b3_list_def decode_b3_def reflected_strip_def reflected_trim_low_def reflected_trim_high_def)
  show "take 161 nested_origin = [2,4,5] @ take 158 (decode_b3_list (rev back))"
    by (subst row, simp add: take_append decode_b3_list_length sizes)
  show "take 12 (rev nested_origin) = [1] @ take 11 (rev (decode_b3_list (rev front)))"
    by (subst row, simp add: take_append decode_b3_list_length sizes)
  show "length nested_origin = 1501" by (subst row, simp add: decode_b3_list_length sizes)
qed

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      val literal = @{thm seed196_tick_3005_half_step}
      val (_, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
      val blocks = HOLogic.dest_list rhs
      fun arg name xs = ((name,0), Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} xs))
      val inst = Drule.infer_instantiate ctxt
        [arg "front" (take 4 (drop 1 blocks)),arg "middle" (take 440 (drop 5 blocks)),
         arg "back" (take 55 (drop 445 blocks))]
      fun discharge th = Thm.implies_elim th
        (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
          (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
      val sides = map (funpow 4 discharge o inst) @{thms nested_origin_edges}
      val (_, result) = Local_Theory.note ((@{binding nested_boundaries}, []), sides) lthy
  in result end
\<close>

lemmas nested_width = nested_boundaries(3)
lemma anchor_decimal: "reflected_decimal nested_origin"
proof -
  have pad: "reflected_pad_equiv (reflected_me_word 2 3005 (rev [6,9,1])) nested_origin"
    using reflected_wave_padding_equiv[where m=2 and seed="[6,9,1]" and t=3005] by simp
  show ?thesis using reflected_readout_pad_decimal[OF pad] by (simp add: list_all_iff)
qed

lemma anchor_ne: "nested_origin \<noteq> []"
  using nested_width by auto

lemma anchor_future:
  assumes chain: "guard_reaches 384 False 151 n f n' f' bs rs"
    and near: "guard_subset n' n" and far: "guard_subset f' f"
    and an: "guard_admits (take 161 nested_origin) n"
    and af: "guard_admits (take 12 (rev nested_origin)) f"
  shows "length ((reflected_physical_word 2 ^^ (3005+k)) [6,9,1]) =
    1501 + (k div 384) * sum_list bs + sum_list (take (k mod 384) bs) \<and>
    rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+k)) [6,9,1]) k = rs ! (k mod 384)"
proof -
  have pos: "0 < (384::nat)" and par: "even (384::nat)" by simp_all
  have n: "guard_admits (if False then rev nested_origin else nested_origin) n"
    using admit_from_take[OF an] by simp
  have f: "guard_admits (if False then nested_origin else rev nested_origin) f"
    using admit_from_take[OF af] by simp
  note result = guard_reaches_all_future[OF pos par chain near far anchor_decimal anchor_ne n f, of k]
  show ?thesis using result by (simp only: add.commute[of 3005 k] funpow_add comp_apply nested_width)
qed

lemma normalize_period:
  "guard_reaches p False 151 n f n' f' bs rs \<Longrightarrow> p = 384 \<Longrightarrow>
   guard_reaches 384 False 151 n f n' f' bs rs" by simp

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      fun discharge th tactic =
        let val fact = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
            (fn {context,...} => tactic context)
        in Thm.implies_elim th fact end
      val chain = discharge (@{thm normalize_period} OF [@{thm cut151_chain}])
        (fn context => simp_tac context 1)
      val pending = @{thm anchor_future} OF
        [chain,@{thm cut151_near_closes},@{thm cut151_far_closes}]
      fun admit context =
        let val ss = fold Simplifier.add_simp
              @{thms nested_boundaries(1,2)[simplified] decode_b3_list_def decode_b3_def} context
            val pack = Simplifier.add_simp @{thm t_pack_def} context
        in simp_tac ss 1 THEN
          REPEAT_DETERM (resolve_tac context [@{thm admit_cons}] 1 THEN
            SOLVED' (simp_tac pack) 1) THEN
          TRY (resolve_tac context [@{thm admit_nil}] 1 THEN simp_tac context 1) end
      val future = discharge (discharge pending admit) admit
      val _ = if Thm.nprems_of future = 0 andalso null (Thm_Deps.all_oracles [future])
        andalso not (Thm_Deps.has_skip_proof [future]) then ()
        else error "Cut 151 requires an unconditional kernel theorem"
      val (_, result) = Local_Theory.note ((@{binding seed196_cut151_future}, []), [future]) lthy
  in result end
\<close>

ML \<open>
  val checked = @{thms nested_boundaries nested_width anchor_future seed196_cut151_future};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted Seed196_Nested_Binding facts";
\<close>
end
