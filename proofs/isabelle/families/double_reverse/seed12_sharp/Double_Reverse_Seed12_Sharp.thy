theory Double_Reverse_Seed12_Sharp
  imports Double_Reverse_Seed12_Readout.Double_Reverse_Seed12_Readout
    Double_Reverse_Seed1_Readout.Double_Reverse_Seed1_Readout
begin

lemma seed12_split192: "seed12_cut_stream (2 + 192) \<noteq> seed12_cut_stream 2"
  unfolding seed12_cut_stream_def by (simp only: seed12_cut108_future[THEN conjunct2]; simp)

lemma seed12_split288: "seed12_cut_stream (90 + 288) \<noteq> seed12_cut_stream 90"
  unfolding seed12_cut_stream_def by (simp only: seed12_cut108_future[THEN conjunct2]; simp)

theorem seed12_cut108_primitive:
  assumes p: "\<And>k. seed12_cut_stream (k+p) = seed12_cut_stream k" and positive: "0 < p"
  shows "576 \<le> p"
proof (rule ccontr)
  assume "\<not>576 \<le> p"
  then have small: "gcd p 576 < 576" using gcd_le1_nat[of p 576] positive by arith
  note g = period_gcd[OF p seed12_cut_period]
  show False using proper_factor_576[OF gcd_dvd2 small]
    by (meson period_multiple[where f=seed12_cut_stream and p="gcd p 576", OF g] seed12_split192 seed12_split288)
qed

lemma seed12_previous:
  assumes split: "m_rev3 0 (chunk_pairs [21] 787) [] = 173 # middle @ 575 # front @ [988]"
    and len: "length front = 34" "length middle = 226"
  shows "((reflected_physical_word 2 ^^ 1575) [2,1]) ! 107 = 5"
proof -
  let ?w = "(reflected_physical_word 2 ^^ 1575) [2,1]"
  have d: "reflected_decimal [2::nat,1]" by simp
  have wave: "reflected_pad_equiv (reflected_me_word 2 1575 [1,2]) ?w"
    using reflected_wave_padding_equiv[where m=2 and t=1575, OF _ d] by simp
  have step: "reflected_me_word 2 1575 [1,2] =
      reflected_padded_multiply 2 (reflected_me_word 2 (2*787) [1,2])"
    using reflected_me_word.simps(2)[where m=2 and t=1574 and source="[1,2]"] by simp
  have chunk: "reflected_pad_equiv
      (decode_b3_list (rev (m_rev3 0 (chunk_pairs [21] 787) []))) (reflected_me_word 2 1575 [1,2])"
    unfolding step by (rule chunk_half_sound[OF seed12_initial[THEN conjunct1] seed12_initial[THEN conjunct2], THEN conjunct2])
  have raw: "reflected_strip ?w = [8,8,9] @ decode_b3_list (rev front) @
      [5,7,5] @ decode_b3_list (rev middle) @ [3,7,1]"
    using reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF chunk wave]]
    by (simp add: split decode_b3_list_def decode_b3_def reflected_strip_def reflected_trim_low_def reflected_trim_high_def)
  have width: "length ?w = 789"
    using seed12_width_transfer[of 1562] seed97_width_four_phase(3)[of 390] by simp
  have eq: "length (reflected_strip ?w) = length ?w"
    by (subst raw, subst width, simp add: decode_b3_list_length len)
  show ?thesis by (subst strip_full_length[OF eq, symmetric], subst raw,
    simp add: nth_append decode_b3_list_length len)
qed

local_setup \<open>fn lthy =>
  let val ctxt = Local_Theory.target_of lthy
      val literal = @{thm seed12_788_half_step}
      val (_, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of literal))
      val blocks = HOLogic.dest_list rhs
      fun arg name xs = ((name,0), Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} xs))
      val goal = Drule.infer_instantiate ctxt [arg "front" (take 34 (drop 228 blocks)),
        arg "middle" (take 226 (drop 1 blocks))] @{thm seed12_previous}
      fun discharge th = Thm.implies_elim th
        (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of th 1))
          (fn {context,...} => simp_tac (Simplifier.add_simp literal context) 1))
      val (_, result) = Local_Theory.note ((@{binding seed12_cut108_previous}, []), [funpow 3 discharge goal]) lthy
  in result end
\<close>

theorem seed12_cut108_least_start:
  assumes period: "\<And>t. start \<le> t \<Longrightarrow>
    rail_digit True 108 ((reflected_physical_word 2 ^^ (t+576)) [2,1]) (t+576) =
    rail_digit True 108 ((reflected_physical_word 2 ^^ t) [2,1]) t"
  shows "1576 \<le> start"
proof (rule ccontr)
  assume "\<not> 1576 \<le> start"
  then have before: "start \<le> 1575" by arith
  have early: "rail_digit True 108 ((reflected_physical_word 2 ^^ 1575) [2,1]) 1575 = 5"
    using seed12_cut108_previous by (simp add: rail_digit_def)
  have "seed12_cut_stream 575 = 7"
    unfolding seed12_cut_stream_def by (simp only: seed12_cut108_future[THEN conjunct2]; simp)
  then have late: "rail_digit True 108 ((reflected_physical_word 2 ^^ 2151) [2,1]) 2151 = 7"
    by (simp add: seed12_cut_stream_def rail_digit_def)
  show False using period[OF before] early late by simp
qed

ML \<open>
  val checked = @{thms seed12_cut108_return seed12_cut108_primitive seed12_cut108_least_start};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 12 period";
\<close>
end
