theory Double_Reverse_Seed12_Readout
  imports Double_Reverse_Seed12_Closure.Double_Reverse_Seed12_Closure
    Double_Reverse_Seed12_Slices.Double_Reverse_Seed12_Slices
begin

abbreviation anchor_word where
  "anchor_word \<equiv> (reflected_physical_word 2 ^^ 1576) [2,1]"

lemma anchor_decimal: "reflected_decimal anchor_word"
proof -
  have pad: "reflected_pad_equiv (reflected_me_word 2 1576 (rev [2,1])) (rev anchor_word)"
    using reflected_wave_padding_equiv[where m=2 and seed="[2,1]" and t=1576] by simp
  show ?thesis using reflected_readout_pad_decimal[OF pad] by (simp add: list_all_iff)
qed

lemma anchor_ne: "anchor_word \<noteq> []"
  using seed12_width_1576 by auto

lemma anchor_future:
  assumes chain: "guard_reaches 576 True 108 n f n' f' bs rs"
    and near: "guard_subset n' n" and far: "guard_subset f' f"
    and an: "guard_admits (take 121 (rev anchor_word)) n"
    and af: "guard_admits (take 12 anchor_word) f"
  shows "length ((reflected_physical_word 2 ^^ (1576+k)) [2,1]) =
    790 + (k div 576) * sum_list bs + sum_list (take (k mod 576) bs) \<and>
    rail_digit True 108 ((reflected_physical_word 2 ^^ (1576+k)) [2,1]) k = rs ! (k mod 576)"
proof -
  have pos: "0 < (576::nat)" and par: "even (576::nat)" by simp_all
  have n: "guard_admits (if True then rev anchor_word else anchor_word) n"
    using admit_from_take[OF an] by simp
  have f: "guard_admits (if True then anchor_word else rev anchor_word) f"
    using admit_from_take[OF af] by simp
  note result = guard_reaches_all_future[OF pos par chain near far anchor_decimal anchor_ne n f, of k]
  show ?thesis using result by (simp only: add.commute[of 1576 k] funpow_add comp_apply seed12_width_1576)
qed

lemma normalize_period:
  "guard_reaches p True 108 n f n' f' bs rs \<Longrightarrow> p = 576 \<Longrightarrow>
   guard_reaches 576 True 108 n f n' f' bs rs" by simp

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      fun discharge th tactic =
        let val fact = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
            (fn {context,...} => tactic context)
        in Thm.implies_elim th fact end
      val chain = discharge (@{thm normalize_period} OF [@{thm cut108_chain}])
        (fn context => simp_tac context 1)
      val pending = @{thm anchor_future} OF
        [chain,@{thm cut108_near_closes},@{thm cut108_far_closes}]
      fun admit context =
        let val ss = fold Simplifier.add_simp
              @{thms seed12_boundaries[simplified] decode_b3_list_def decode_b3_def} context
            val pack = Simplifier.add_simp @{thm t_pack_def} context
        in simp_tac ss 1 THEN
          REPEAT_DETERM (resolve_tac context [@{thm admit_cons}] 1 THEN
            SOLVED' (simp_tac pack) 1) THEN
          TRY (resolve_tac context [@{thm admit_nil}] 1 THEN simp_tac context 1) end
      fun admission th = Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
        (fn {context,...} => admit context)
      val near = admission pending
      val with_near = Thm.implies_elim pending near
      val far = admission with_near
      val future = Thm.implies_elim with_near far
      val _ = if Thm.nprems_of future = 0 andalso null (Thm_Deps.all_oracles [future])
        andalso not (Thm_Deps.has_skip_proof [future]) then ()
        else error "Cut 108 requires an unconditional kernel theorem"
      val (_, bound) = Local_Theory.note
        ((@{binding rail_108_guard_inputs}, []), [chain,near,far]) lthy
      val (_, result) = Local_Theory.note ((@{binding seed12_cut108_future}, []), [future]) bound
  in result end
\<close>

definition seed12_cut_stream :: "nat \<Rightarrow> nat" where
  "seed12_cut_stream k = rail_digit True 108 ((reflected_physical_word 2 ^^ (1576+k)) [2,1]) k"

lemma seed12_cut_period: "seed12_cut_stream (k+576) = seed12_cut_stream k"
  unfolding seed12_cut_stream_def by (simp only: seed12_cut108_future[THEN conjunct2] mod_add_self2)

theorem seed12_cut108_return:
  "rail_digit True 108 ((reflected_physical_word 2 ^^ (1576+k+576)) [2,1]) (1576+k+576) =
   rail_digit True 108 ((reflected_physical_word 2 ^^ (1576+k)) [2,1]) (1576+k)"
  using seed12_cut_period[of k] by (simp add: seed12_cut_stream_def rail_digit_def add.assoc)

ML \<open>
  val checked = @{thms seed12_cut108_return};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 12 readout";
\<close>
end
