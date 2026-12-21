theory Double_Reverse_Guard_Rules
  imports Double_Reverse_Overlap_Guard
begin

text \<open>Structural inference-rule helpers for zero-oracle ML kernel tactics
driving base-1000 anchor replay and finite overlap-guard closure.\<close>

section \<open>Base-1000 M/E stepping and anchor extraction\<close>

lemma m_rev3_nil0: "m_rev3 0 [] acc = acc" by simp
lemma m_rev3_nil1: "m_rev3 1 [] acc = 1 # acc" by simp
lemma m_rev3_cons_step:
  "(2 * b + c) div 1000 = c' \<Longrightarrow> (2 * b + c) mod 1000 = b' \<Longrightarrow>
    m_rev3 c' bs (b' # acc) = res \<Longrightarrow> m_rev3 c (b # bs) acc = res"
  by (simp add: Let_def)

lemma e_rev3_nil0: "e_rev3 0 [] acc = acc" by simp
lemma e_rev3_nil1: "e_rev3 1 [] acc = 100 # acc" by simp
lemma e_rev3_cons_step:
  "e_step3 c b = (b', c') \<Longrightarrow>
    e_rev3 c' bs (b' # acc) = res \<Longrightarrow> e_rev3 c (b # bs) acc = res"
  by (simp add: Let_def)

lemma pad_init_one:
  "list_all (\<lambda>b::nat. b < 1000) [1] \<and>
    reflected_pad_equiv (decode_b3_list [1]) (reflected_me_word 2 0 [1])"
proof -
  have d1: "reflected_decimal [1::nat]" by simp
  have d10: "reflected_decimal [1::nat, 0]" by simp
  have h1: "reflected_pad_equiv [1, 0] [1]"
    using reflected_pad_equiv.high[OF d1] by simp
  have h2: "reflected_pad_equiv [1, 0, 0] [1, 0]"
    using reflected_pad_equiv.high[OF d10] by simp
  show ?thesis using reflected_pad_equiv.compose[OF h2 h1]
    by (simp add: decode_b3_list_def decode_b3_def)
qed

lemma pad_even_step:
  assumes prev: "list_all (\<lambda>b. b < 1000) bs \<and>
      reflected_pad_equiv (decode_b3_list bs) (reflected_me_word 2 t [1])"
    and ev: "even t"
    and m: "m_rev3 0 bs [] = mid"
  shows "list_all (\<lambda>b. b < 1000) mid \<and>
    reflected_pad_equiv (decode_b3_list (rev mid)) (reflected_me_word 2 (Suc t) [1])"
  using m_rev3_pad_step[OF prev[THEN conjunct1] prev[THEN conjunct2]] ev m by simp

lemma pad_odd_step:
  assumes prev: "list_all (\<lambda>b. b < 1000) mid \<and>
      reflected_pad_equiv (decode_b3_list (rev mid)) (reflected_me_word 2 t [1])"
    and od: "odd t"
    and e: "e_rev3 0 mid [] = nxt"
  shows "list_all (\<lambda>b. b < 1000) nxt \<and>
    reflected_pad_equiv (decode_b3_list nxt) (reflected_me_word 2 (Suc t) [1])"
  using e_rev3_pad_step[OF prev[THEN conjunct1] prev[THEN conjunct2]] od e by simp

lemma pad_pair_step:
  assumes prev: "list_all (\<lambda>b. b < 1000) bs \<and>
      reflected_pad_equiv (decode_b3_list bs) (reflected_me_word 2 (2 * k) [1])"
    and m: "m_rev3 0 bs [] = mid"
    and e: "e_rev3 0 mid [] = nxt"
  shows "list_all (\<lambda>b. b < 1000) nxt \<and>
    reflected_pad_equiv (decode_b3_list nxt) (reflected_me_word 2 (2 * Suc k) [1])"
proof -
  have s1: "list_all (\<lambda>b. b < 1000) mid \<and>
      reflected_pad_equiv (decode_b3_list (rev mid)) (reflected_me_word 2 (Suc (2 * k)) [1])"
    by (rule pad_even_step[OF prev _ m]) simp
  have s2: "list_all (\<lambda>b. b < 1000) nxt \<and>
      reflected_pad_equiv (decode_b3_list nxt) (reflected_me_word 2 (Suc (Suc (2 * k))) [1])"
    by (rule pad_odd_step[OF s1 _ e]) simp
  show ?thesis using s2 by simp
qed

lemma pad_drop0_even:
  assumes "list_all (\<lambda>b. b < 1000) (0 # bs) \<and> reflected_pad_equiv (decode_b3_list (0 # bs)) w"
  shows "list_all (\<lambda>b. b < 1000) bs \<and> reflected_pad_equiv (decode_b3_list bs) w"
proof -
  have hbs: "list_all (\<lambda>b. b < 1000) bs" using assms by simp
  have d0: "reflected_pad_equiv (decode_b3_list bs) (decode_b3_list (0 # bs))"
    by (rule reflected_pad_equiv.symmetric[OF decode_b3_drop_zero_head[OF hbs]])
  show ?thesis using hbs reflected_pad_equiv.compose[OF d0 assms[THEN conjunct2]] by blast
qed

lemma pad_drop0_odd:
  assumes "list_all (\<lambda>b. b < 1000) (0 # bs) \<and>
      reflected_pad_equiv (decode_b3_list (rev (0 # bs))) w"
  shows "list_all (\<lambda>b. b < 1000) bs \<and> reflected_pad_equiv (decode_b3_list (rev bs)) w"
proof -
  have hbs: "list_all (\<lambda>b. b < 1000) bs" using assms by simp
  have d: "reflected_decimal (decode_b3_list (rev bs))"
    using hbs by (simp add: decode_b3_list_decimal)
  have h1: "reflected_pad_equiv (decode_b3_list (rev bs) @ [0]) (decode_b3_list (rev bs))"
    by (rule reflected_pad_equiv.high[OF d])
  have h2: "reflected_pad_equiv ((decode_b3_list (rev bs) @ [0]) @ [0])
      (decode_b3_list (rev bs) @ [0])"
    using d by (intro reflected_pad_equiv.high) simp
  have h3: "reflected_pad_equiv (((decode_b3_list (rev bs) @ [0]) @ [0]) @ [0])
      ((decode_b3_list (rev bs) @ [0]) @ [0])"
    using d by (intro reflected_pad_equiv.high) simp
  have eq0: "reflected_pad_equiv (decode_b3_list (rev bs)) (decode_b3_list (rev (0 # bs)))"
    using reflected_pad_equiv.symmetric[OF
        reflected_pad_equiv.compose[OF h3 reflected_pad_equiv.compose[OF h2 h1]]]
    by (simp add: decode_b3_list_def decode_b3_def)
  show ?thesis using hbs reflected_pad_equiv.compose[OF eq0 assms[THEN conjunct2]] by blast
qed

lemma reflected_trim_low_last:
  assumes "reflected_trim_low xs \<noteq> []"
  shows "last (reflected_trim_low xs) = last xs"
  using assms
  by (induction xs) (auto simp: reflected_trim_low_def split: if_splits)

lemma double_nonzero_edges:
  assumes q_trim: "reflected_trim_high w = w" and q_ne': "w \<noteq> []"
    and q_dec: "reflected_decimal w" and q_last_ne5: "last w \<noteq> 5"
  shows "reflected_physical_word 2 w \<noteq> [] \<and> last (reflected_physical_word 2 w) \<noteq> 0
    \<and> hd (reflected_physical_word 2 w) \<noteq> 0"
proof -
  let ?q = "w"
  let ?p = "reflected_physical_word 2 w"
  have q_last_pos: "last ?q > 0"
    by (rule trim_high_last_pos[OF q_trim q_ne'])
  have q_last_lt10: "last ?q < 10" using q_dec q_ne' by (simp add: list_all_iff)
  have p_eq_step: "?p = reflected_physical_word 2 ?q" by simp
  let ?body = "fst (decimal_block_run 2 (rev ?q) 0)"
  have blen: "length ?body = length ?q" using reflected_digit_pass_length[of 2 "rev ?q" 0] by simp
  have b0: "?body ! 0 = (2 * last ?q) mod 10"
  proof -
    have n0: "rev ?q ! 0 = last ?q" using hd_conv_nth[of "rev ?q"] q_ne' by (simp add: hd_rev)
    show ?thesis using decimal_block_run_nth[of "rev ?q" 0 False] q_dec q_ne' n0
      by (simp add: list_all_iff)
  qed
  have b0_pos: "?body ! 0 \<noteq> 0"
  proof -
    have cases: "last ?q = 1 \<or> last ?q = 2 \<or> last ?q = 3 \<or> last ?q = 4 \<or>
        last ?q = 6 \<or> last ?q = 7 \<or> last ?q = 8 \<or> last ?q = 9"
      using q_last_pos q_last_ne5 q_last_lt10 by linarith
    show ?thesis using cases b0 by auto
  qed
  have p_last_pos: "?p \<noteq> [] \<and> last ?p \<noteq> 0 \<and> hd ?p \<noteq> 0"
  proof -
    have p_raw: "?p = reflected_trim_high (?body @ [snd (decimal_block_run 2 (rev ?q) 0)])"
      using p_eq_step by (simp add: reflected_physical_word_def reflected_padded_multiply_def Let_def)
    have bne: "?body \<noteq> []" using blen q_ne' by auto
    have h_raw: "hd (?body @ [snd (decimal_block_run 2 (rev ?q) 0)]) = ?body ! 0"
      using bne by (simp add: hd_append hd_conv_nth)
    have nonz: "hd (?body @ [snd (decimal_block_run 2 (rev ?q) 0)]) \<in> set (?body @ [snd (decimal_block_run 2 (rev ?q) 0)])"
      by (rule hd_in_set) simp
    have p_ne: "?p \<noteq> []" using p_raw nonz h_raw b0_pos
      by (auto simp: reflected_trim_high_def)
    have p_last: "last ?p \<noteq> 0"
    proof -
      have pt: "reflected_trim_high ?p = ?p"
        by (simp add: p_eq_step reflected_physical_word_def reflected_trim_high_def)
      show ?thesis using trim_high_last_pos[OF pt p_ne] by simp
    qed
    have p_hd: "hd ?p = ?body ! 0"
    proof -
      have split: "rev (?body @ [snd (decimal_block_run 2 (rev ?q) 0)]) =
          takeWhile ((=) 0) (rev (?body @ [snd (decimal_block_run 2 (rev ?q) 0)])) @
          dropWhile ((=) 0) (rev (?body @ [snd (decimal_block_run 2 (rev ?q) 0)]))"
        by simp
      have rev_eq: "?body @ [snd (decimal_block_run 2 (rev ?q) 0)] =
          ?p @ rev (takeWhile ((=) 0) (rev (?body @ [snd (decimal_block_run 2 (rev ?q) 0)])))"
        using arg_cong[where f=rev, OF split] p_raw by (simp add: reflected_trim_high_def)
      show ?thesis using arg_cong[where f=hd, OF rev_eq] h_raw p_ne by simp
    qed
    show ?thesis using p_ne p_last p_hd b0_pos by simp
  qed
  show ?thesis by (rule p_last_pos)
qed

lemma anchor_from_pad_equiv:
  assumes q_eq: "reflected_pad_equiv (decode_b3_list (rev qbs))
      (reflected_me_word 2 (Suc (2 * k)) [1])"
    and p_eq: "reflected_pad_equiv (decode_b3_list pbs)
      (reflected_me_word 2 (2 * Suc k) [1])"
    and q_ne: "reflected_strip (decode_b3_list (rev qbs)) \<noteq> []"
    and q_last: "last (reflected_strip (decode_b3_list (rev qbs))) \<noteq> 5"
  shows "reflected_strip ((reflected_physical_word 2 ^^ (Suc (2 * k))) [1]) =
      reflected_strip (decode_b3_list (rev qbs))"
    and "rev ((reflected_physical_word 2 ^^ (2 * Suc k)) [1]) =
      reflected_strip (decode_b3_list pbs)"
proof -
  let ?q = "(reflected_physical_word 2 ^^ (Suc (2 * k))) [1]"
  let ?p = "(reflected_physical_word 2 ^^ (2 * Suc k)) [1]"
  have two: "(2::nat) = 2 \<or> 2 = 5" by simp
  have d1: "reflected_decimal [1::nat]" by simp
  have qw: "reflected_pad_equiv (reflected_me_word 2 (Suc (2 * k)) [1]) ?q"
    using reflected_wave_padding_equiv[OF two d1, of "Suc (2 * k)"] by simp
  have pw: "reflected_pad_equiv (reflected_me_word 2 (2 * Suc k) [1]) (rev ?p)"
    using reflected_wave_padding_equiv[OF two d1, of "2 * Suc k"] by simp
  have qs: "reflected_strip (decode_b3_list (rev qbs)) = reflected_strip ?q"
    by (rule reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF q_eq qw]])
  show "reflected_strip ?q = reflected_strip (decode_b3_list (rev qbs))"
    by (rule sym, rule qs)
  have ps: "reflected_strip (decode_b3_list pbs) = reflected_strip (rev ?p)"
    by (rule reflected_pad_equiv_strip[OF reflected_pad_equiv.compose[OF p_eq pw]])
  have q_trim: "reflected_trim_high ?q = ?q"
    by (simp add: reflected_physical_word_def reflected_trim_high_def)
  have q_ne': "?q \<noteq> []" using q_ne qs
    unfolding reflected_strip_def reflected_trim_low_def reflected_trim_high_def by auto
  have q_last_eq: "last ?q = last (reflected_strip ?q)"
    using reflected_trim_low_last[of ?q] q_ne qs q_trim unfolding reflected_strip_def by simp
  have q_last_ne5: "last ?q \<noteq> 5" using q_last qs q_last_eq by simp
  have q_dec: "reflected_decimal ?q" using reflected_readout_pad_decimal[OF qw] by blast
  have p_last_pos: "?p \<noteq> [] \<and> last ?p \<noteq> 0 \<and> hd ?p \<noteq> 0"
    using double_nonzero_edges[OF q_trim q_ne' q_dec q_last_ne5] by simp
  have rp_strip: "reflected_strip (rev ?p) = rev ?p"
    using reflected_strip_canonical[of "rev ?p"] p_last_pos by (simp add: hd_rev last_rev)
  show "rev ?p = reflected_strip (decode_b3_list pbs)" using ps rp_strip by simp
qed

section \<open>Guarded chain transitivity\<close>

definition guard_reaches ::
    "nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow>
     nat list list \<Rightarrow> nat list list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "guard_reaches n is_comp cut n0 f0 nn fn bs rs \<longleftrightarrow>
    length bs = n \<and> length rs = n \<and>
    (\<forall>w. reflected_decimal w \<longrightarrow> w \<noteq> [] \<longrightarrow>
      guard_admits (if is_comp then rev w else w) n0 \<longrightarrow>
      guard_admits (if is_comp then w else rev w) f0 \<longrightarrow>
      (let wn = (reflected_physical_word 2 ^^ n) w in
        reflected_decimal wn \<and> wn \<noteq> [] \<and>
        length wn = length w + sum_list bs \<and>
        guard_admits (if (even n) = is_comp then rev wn else wn) nn \<and>
        guard_admits (if (even n) = is_comp then wn else rev wn) fn \<and>
        (\<forall>j < n. length ((reflected_physical_word 2 ^^ j) w) = length w + sum_list (take j bs) \<and>
                 rail_digit is_comp cut ((reflected_physical_word 2 ^^ j) w) j = rs ! j)))"

lemma guard_reaches_zero:
  "guard_reaches 0 is_comp cut n0 f0 n0 f0 [] []"
  unfolding guard_reaches_def by simp

lemma guard_reaches_step_ng:
  assumes ng: "guard_ng_sound n0 n1"
    and gr: "guard_gr_sound b f0 f1"
    and rd: "guard_reads_digit n0 (cut - 1) r"
    and rest: "guard_reaches n False cut n1 f1 nn fn bs rs"
  shows "guard_reaches (Suc n) True cut n0 f0 nn fn (b # bs) (r # rs)"
  unfolding guard_reaches_def
proof (intro conjI allI impI)
  show "length (b # bs) = Suc n" and "length (r # rs) = Suc n"
    using rest unfolding guard_reaches_def by simp_all
next
  fix w assume dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and an: "guard_admits (if True then rev w else w) n0"
    and af: "guard_admits (if True then w else rev w) f0"
  let ?w1 = "reflected_physical_word 2 w"
  note st = guard_two_sided_step[OF dec ne _ _ ng gr]
  have s1: "reflected_decimal ?w1" "?w1 \<noteq> []" "length ?w1 = length w + b"
    "guard_admits ?w1 n1" "guard_admits (rev ?w1) f1"
    using st an af by simp_all
  have r0: "rail_digit True cut w 0 = r"
  proof -
    have len: "cut - 1 + 2 < length (rev w)"
      using an rd unfolding guard_admits_def guard_reads_digit_def by simp
    have rdec: "reflected_decimal (rev w)" using dec by (simp add: list_all_iff)
    have a0: "rev w ! (cut - 1) < 10" and a1: "rev w ! (cut - 1 + 1) < 10"
      and a2: "rev w ! (cut - 1 + 2) < 10"
      using dec_nth3[OF rdec len] by simp_all
    have in0: "word_triple (rev w) (cut - 1) \<in> set (n0 ! (cut - 1))"
      using an rd unfolding guard_admits_def guard_reads_digit_def by simp
    show ?thesis using rd in0 word_triple_unpack(2)[OF a0 a1 a2]
      unfolding guard_reads_digit_def word_triple_def rail_digit_def by simp
  qed
  have rr: "reflected_decimal ((reflected_physical_word 2 ^^ n) ?w1) \<and>
      (reflected_physical_word 2 ^^ n) ?w1 \<noteq> [] \<and>
      length ((reflected_physical_word 2 ^^ n) ?w1) = length ?w1 + sum_list bs \<and>
      guard_admits (if (even n) = False then rev ((reflected_physical_word 2 ^^ n) ?w1) else (reflected_physical_word 2 ^^ n) ?w1) nn \<and>
      guard_admits (if (even n) = False then (reflected_physical_word 2 ^^ n) ?w1 else rev ((reflected_physical_word 2 ^^ n) ?w1)) fn \<and>
      (\<forall>j < n. length ((reflected_physical_word 2 ^^ j) ?w1) = length ?w1 + sum_list (take j bs) \<and>
               rail_digit False cut ((reflected_physical_word 2 ^^ j) ?w1) j = rs ! j)"
    using rest[unfolded guard_reaches_def, THEN conjunct2, THEN conjunct2, rule_format,
        OF s1(1) s1(2)] s1(4,5) by (simp add: Let_def)
  have shift_pow: "\<And>j. (reflected_physical_word 2 ^^ Suc j) w = (reflected_physical_word 2 ^^ j) ?w1"
    by (simp add: funpow_swap1)
  have shift_rail: "\<And>j. rail_digit True cut ((reflected_physical_word 2 ^^ Suc j) w) (Suc j) =
      rail_digit False cut ((reflected_physical_word 2 ^^ j) ?w1) j"
    unfolding rail_digit_def by (simp add: funpow_swap1)
  show "let wn = (reflected_physical_word 2 ^^ Suc n) w in
      reflected_decimal wn \<and> wn \<noteq> [] \<and>
      length wn = length w + sum_list (b # bs) \<and>
      guard_admits (if (even (Suc n)) = True then rev wn else wn) nn \<and>
      guard_admits (if (even (Suc n)) = True then wn else rev wn) fn \<and>
      (\<forall>j < Suc n. length ((reflected_physical_word 2 ^^ j) w) = length w + sum_list (take j (b # bs)) \<and>
                   rail_digit True cut ((reflected_physical_word 2 ^^ j) w) j = (r # rs) ! j)"
    using rr s1(3) r0 shift_pow shift_rail
    by (auto simp: Let_def funpow_swap1 less_Suc_eq_0_disj)
qed

lemma guard_reaches_step_gr:
  assumes ng: "guard_ng_sound f0 f1"
    and gr: "guard_gr_sound b n0 n1"
    and rd: "guard_reads_digit n0 (cut - 1) r"
    and rest: "guard_reaches n True cut n1 f1 nn fn bs rs"
  shows "guard_reaches (Suc n) False cut n0 f0 nn fn (b # bs) (r # rs)"
  unfolding guard_reaches_def
proof (intro conjI allI impI)
  show "length (b # bs) = Suc n" and "length (r # rs) = Suc n"
    using rest unfolding guard_reaches_def by simp_all
next
  fix w assume dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and an: "guard_admits (if False then rev w else w) n0"
    and af: "guard_admits (if False then w else rev w) f0"
  let ?w1 = "reflected_physical_word 2 w"
  note st = guard_two_sided_step[OF dec ne _ _ ng gr]
  have s1: "reflected_decimal ?w1" "?w1 \<noteq> []" "length ?w1 = length w + b"
    "guard_admits (rev ?w1) n1" "guard_admits ?w1 f1"
    using st an af by simp_all
  have r0: "rail_digit False cut w 0 = r"
  proof -
    have len: "cut - 1 + 2 < length w"
      using an rd unfolding guard_admits_def guard_reads_digit_def by simp
    have a0: "w ! (cut - 1) < 10" and a1: "w ! (cut - 1 + 1) < 10"
      and a2: "w ! (cut - 1 + 2) < 10"
      using dec_nth3[OF dec len] by simp_all
    have in0: "word_triple w (cut - 1) \<in> set (n0 ! (cut - 1))"
      using an rd unfolding guard_admits_def guard_reads_digit_def by simp
    show ?thesis using rd in0 word_triple_unpack(2)[OF a0 a1 a2]
      unfolding guard_reads_digit_def word_triple_def rail_digit_def by simp
  qed
  have rr: "reflected_decimal ((reflected_physical_word 2 ^^ n) ?w1) \<and>
      (reflected_physical_word 2 ^^ n) ?w1 \<noteq> [] \<and>
      length ((reflected_physical_word 2 ^^ n) ?w1) = length ?w1 + sum_list bs \<and>
      guard_admits (if (even n) = True then rev ((reflected_physical_word 2 ^^ n) ?w1) else (reflected_physical_word 2 ^^ n) ?w1) nn \<and>
      guard_admits (if (even n) = True then (reflected_physical_word 2 ^^ n) ?w1 else rev ((reflected_physical_word 2 ^^ n) ?w1)) fn \<and>
      (\<forall>j < n. length ((reflected_physical_word 2 ^^ j) ?w1) = length ?w1 + sum_list (take j bs) \<and>
               rail_digit True cut ((reflected_physical_word 2 ^^ j) ?w1) j = rs ! j)"
    using rest[unfolded guard_reaches_def, THEN conjunct2, THEN conjunct2, rule_format,
        OF s1(1) s1(2)] s1(4,5) by (simp add: Let_def)
  have shift_pow: "\<And>j. (reflected_physical_word 2 ^^ Suc j) w = (reflected_physical_word 2 ^^ j) ?w1"
    by (simp add: funpow_swap1)
  have shift_rail: "\<And>j. rail_digit False cut ((reflected_physical_word 2 ^^ Suc j) w) (Suc j) =
      rail_digit True cut ((reflected_physical_word 2 ^^ j) ?w1) j"
    unfolding rail_digit_def by (simp add: funpow_swap1)
  show "let wn = (reflected_physical_word 2 ^^ Suc n) w in
      reflected_decimal wn \<and> wn \<noteq> [] \<and>
      length wn = length w + sum_list (b # bs) \<and>
      guard_admits (if (even (Suc n)) = False then rev wn else wn) nn \<and>
      guard_admits (if (even (Suc n)) = False then wn else rev wn) fn \<and>
      (\<forall>j < Suc n. length ((reflected_physical_word 2 ^^ j) w) = length w + sum_list (take j (b # bs)) \<and>
                   rail_digit False cut ((reflected_physical_word 2 ^^ j) w) j = (r # rs) ! j)"
    using rr s1(3) r0 shift_pow shift_rail
    by (auto simp: Let_def funpow_swap1 less_Suc_eq_0_disj)
qed

lemma guard_reaches_iterate_cycles:
  assumes p_pos: "0 < p" and p_even: "even p"
    and chain: "guard_reaches p is_comp cut n0 f0 np fp bs rs"
    and cn: "guard_subset np n0" and cf: "guard_subset fp f0"
    and dec0: "reflected_decimal w0" and ne0: "w0 \<noteq> []"
    and an0: "guard_admits (if is_comp then rev w0 else w0) n0"
    and af0: "guard_admits (if is_comp then w0 else rev w0) f0"
  shows "let wc = (reflected_physical_word 2 ^^ (c * p)) w0 in
    reflected_decimal wc \<and> wc \<noteq> [] \<and>
    length wc = length w0 + c * sum_list bs \<and>
    guard_admits (if is_comp then rev wc else wc) n0 \<and>
    guard_admits (if is_comp then wc else rev wc) f0"
proof (induction c)
  case 0
  then show ?case using dec0 ne0 an0 af0 by simp
next
  case (Suc c)
  let ?wc = "(reflected_physical_word 2 ^^ (c * p)) w0"
  have pow_eq: "(reflected_physical_word 2 ^^ (Suc c * p)) w0 =
      (reflected_physical_word 2 ^^ p) ?wc"
    by (simp add: funpow_add add.commute)
  have ih: "reflected_decimal ?wc" "?wc \<noteq> []"
    "length ?wc = length w0 + c * sum_list bs"
    "guard_admits (if is_comp then rev ?wc else ?wc) n0"
    "guard_admits (if is_comp then ?wc else rev ?wc) f0"
    using Suc.IH by (simp_all add: Let_def)
  have st_all: "reflected_decimal ((reflected_physical_word 2 ^^ p) ?wc) \<and>
      (reflected_physical_word 2 ^^ p) ?wc \<noteq> [] \<and>
      length ((reflected_physical_word 2 ^^ p) ?wc) = length ?wc + sum_list bs \<and>
      guard_admits (if (even p) = is_comp then rev ((reflected_physical_word 2 ^^ p) ?wc) else (reflected_physical_word 2 ^^ p) ?wc) np \<and>
      guard_admits (if (even p) = is_comp then (reflected_physical_word 2 ^^ p) ?wc else rev ((reflected_physical_word 2 ^^ p) ?wc)) fp"
    using chain[unfolded guard_reaches_def, THEN conjunct2, THEN conjunct2, rule_format,
        OF ih(1) ih(2) ih(4) ih(5)] by (simp add: Let_def)
  show ?case using st_all ih(3) pow_eq p_even
    guard_admits_mono[OF _ cn] guard_admits_mono[OF _ cf]
    by (simp add: Let_def)
qed

lemma guard_reaches_all_future:
  assumes p_pos: "0 < p" and p_even: "even p"
    and chain: "guard_reaches p is_comp cut n0 f0 np fp bs rs"
    and cn: "guard_subset np n0" and cf: "guard_subset fp f0"
    and dec0: "reflected_decimal w0" and ne0: "w0 \<noteq> []"
    and an0: "guard_admits (if is_comp then rev w0 else w0) n0"
    and af0: "guard_admits (if is_comp then w0 else rev w0) f0"
  shows "length ((reflected_physical_word 2 ^^ k) w0) =
      length w0 + (k div p) * sum_list bs + sum_list (take (k mod p) bs) \<and>
    rail_digit is_comp cut ((reflected_physical_word 2 ^^ k) w0) k = rs ! (k mod p)"
proof -
  let ?c = "k div p"
  let ?r = "k mod p"
  have k_eq: "k = ?r + ?c * p" using div_mult_mod_eq[of k p] by (simp add: mult.commute add.commute)
  have hr: "?r < p" using p_pos by simp
  note cyc = guard_reaches_iterate_cycles[OF p_pos p_even chain cn cf dec0 ne0 an0 af0, of ?c]
  let ?wc = "(reflected_physical_word 2 ^^ (?c * p)) w0"
  have cyc_d: "reflected_decimal ?wc" "?wc \<noteq> []"
    "guard_admits (if is_comp then rev ?wc else ?wc) n0"
    "guard_admits (if is_comp then ?wc else rev ?wc) f0"
    "length ?wc = length w0 + ?c * sum_list bs"
    using cyc by (simp_all add: Let_def)
  have st: "length ((reflected_physical_word 2 ^^ ?r) ?wc) = length ?wc + sum_list (take ?r bs) \<and>
      rail_digit is_comp cut ((reflected_physical_word 2 ^^ ?r) ?wc) ?r = rs ! ?r"
    using chain[unfolded guard_reaches_def, THEN conjunct2, THEN conjunct2, rule_format,
        OF cyc_d(1) cyc_d(2) cyc_d(3) cyc_d(4)] hr by (simp add: Let_def)
  have pow_eq: "(reflected_physical_word 2 ^^ k) w0 = (reflected_physical_word 2 ^^ ?r) ?wc"
    by (subst k_eq, simp only: funpow_add comp_apply)
  have par_eq: "even k = even ?r" using even_mod_even[OF p_even, of k] by simp
  show ?thesis
    unfolding rail_digit_def
    by (simp only: pow_eq par_eq st[THEN conjunct1] cyc_d(5)
          st[THEN conjunct2, unfolded rail_digit_def])
qed

section \<open>Recursive list helpers for fast ML verification\<close>

lemma mem_here: "x \<in> set (x # xs)" by simp
lemma mem_there: "x \<in> set xs \<Longrightarrow> x \<in> set (y # xs)" by simp
lemma sub_nil: "set [] \<subseteq> set ys" by simp
lemma sub_cons: "x \<in> set ys \<Longrightarrow> set xs \<subseteq> set ys \<Longrightarrow> set (x # xs) \<subseteq> set ys" by simp

lemma guard_subset_nil: "guard_subset [] []" unfolding guard_subset_def by simp
lemma guard_subset_cons:
  "set b1 \<subseteq> set b2 \<Longrightarrow> guard_subset g1 g2 \<Longrightarrow> guard_subset (b1 # g1) (b2 # g2)"
  unfolding guard_subset_def
  by (auto simp: less_Suc_eq_0_disj; blast)

definition ng_rows_ok :: "nat list \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "ng_rows_ok prev g g' \<longleftrightarrow>
    length g' = length g \<and>
    (\<forall>i < length g. \<forall>t \<in> set (g ! i). t < 1000 \<and>
      (\<forall>p \<in> set (if i = 0 then prev else g ! (i - 1)).
        p < 1000 \<longrightarrow> p mod 100 = t div 10 \<longrightarrow> ng_step (decimal_double_bit (t_d0 p)) t \<in> set (g' ! i)))"

lemma ng_rows_nil: "ng_rows_ok prev [] []" unfolding ng_rows_ok_def by simp
lemma ng_rows_cons:
  assumes head: "\<forall>t \<in> set b. t < 1000 \<and>
      (\<forall>p \<in> set prev. p < 1000 \<longrightarrow> p mod 100 = t div 10 \<longrightarrow> ng_step (decimal_double_bit (t_d0 p)) t \<in> set b')"
    and tail: "ng_rows_ok b g g'"
  shows "ng_rows_ok prev (b # g) (b' # g')"
  using head tail unfolding ng_rows_ok_def
  by (simp add: All_less_Suc2 nth_Cons')

lemma guard_ng_from_rows:
  assumes head: "\<forall>t \<in> set b. t < 1000 \<and> ng_step False t \<in> set b'"
    and tail: "ng_rows_ok b g g'"
  shows "guard_ng_sound (b # g) (b' # g')"
  using head tail unfolding guard_ng_sound_def ng_rows_ok_def
  by (simp add: All_less_Suc2 nth_Cons')

definition gr_rows_ok :: "nat list list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "gr_rows_ok g g' \<longleftrightarrow>
    length g' = length g \<and>
    (\<forall>j < length g. \<forall>t \<in> set (g ! j). t < 1000 \<and>
      (if Suc j < length g then
         \<forall>q \<in> set (g ! Suc j). q < 1000 \<longrightarrow> q div 10 = t mod 100 \<longrightarrow>
           gr_step t (decimal_double_bit (t_d2 q)) \<in> set (g' ! j)
       else gr_step t False \<in> set (g' ! j) \<and> gr_step t True \<in> set (g' ! j)))"

lemma gr_rows_nil: "gr_rows_ok [] []" unfolding gr_rows_ok_def by simp
lemma gr_rows_single:
  "(\<forall>t \<in> set b. t < 1000 \<and> gr_step t False \<in> set b' \<and> gr_step t True \<in> set b') \<Longrightarrow>
    gr_rows_ok [b] [b']"
  unfolding gr_rows_ok_def by (simp add: All_less_Suc2)

lemma gr_rows_cons2:
  assumes head: "\<forall>t \<in> set b0. t < 1000 \<and>
      (\<forall>q \<in> set b1. q < 1000 \<longrightarrow> q div 10 = t mod 100 \<longrightarrow> gr_step t (decimal_double_bit (t_d2 q)) \<in> set b0')"
    and tail: "gr_rows_ok (b1 # g) g'"
  shows "gr_rows_ok (b0 # b1 # g) (b0' # g')"
  using head tail unfolding gr_rows_ok_def by (auto simp: All_less_Suc2)

lemma guard_gr0_from_rows:
  assumes hd0: "\<forall>t \<in> set b0. 100 \<le> t \<and> t < 1000 \<and> t_carry (t_d0 t) = 0"
    and rows: "gr_rows_ok (b0 # g) g'"
  shows "guard_gr_sound 0 (b0 # g) g'"
  using hd0 rows unfolding guard_gr_sound_def gr_rows_ok_def by auto

definition gr1_rows_ok :: "nat list list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "gr1_rows_ok g g' \<longleftrightarrow>
    length g' + 1 = length g \<and>
    (\<forall>j < length g'. \<forall>t \<in> set (g ! j). t < 1000 \<and>
      (\<forall>q \<in> set (g ! Suc j). q < 1000 \<longrightarrow> q div 10 = t mod 100 \<longrightarrow>
        gr_step t (decimal_double_bit (t_d2 q)) \<in> set (g' ! j)))"

lemma gr1_rows_single: "gr1_rows_ok [b] []" unfolding gr1_rows_ok_def by simp
lemma gr1_rows_cons2:
  assumes head: "\<forall>t \<in> set b0. t < 1000 \<and>
      (\<forall>q \<in> set b1. q < 1000 \<longrightarrow> q div 10 = t mod 100 \<longrightarrow> gr_step t (decimal_double_bit (t_d2 q)) \<in> set b0')"
    and tail: "gr1_rows_ok (b1 # g) g'"
  shows "gr1_rows_ok (b0 # b1 # g) (b0' # g')"
  using head tail unfolding gr1_rows_ok_def by (auto simp: All_less_Suc2)

lemma guard_gr1_from_rows:
  assumes hd0: "\<forall>t \<in> set b0. 100 \<le> t \<and> t < 1000 \<and> t_carry (t_d0 t) = 1"
    and br0: "\<forall>t \<in> set b0. gr_birth t \<in> set b0'"
    and rows: "gr1_rows_ok (b0 # g) g'"
  shows "guard_gr_sound 1 (b0 # g) (b0' # g')"
  using hd0 br0 rows unfolding guard_gr_sound_def gr1_rows_ok_def by auto

lemma guard_reads_zero:
  "(\<forall>t \<in> set b. t_d0 t = d) \<Longrightarrow> guard_reads_digit (b # g) 0 d"
  unfolding guard_reads_digit_def by simp

lemma guard_reads_suc:
  "guard_reads_digit g k d \<Longrightarrow> guard_reads_digit (b # g) (Suc k) d"
  unfolding guard_reads_digit_def by simp

lemma ball_nil: "\<forall>x \<in> set []. P x" by simp
lemma ball_cons: "P x \<Longrightarrow> \<forall>y \<in> set xs. P y \<Longrightarrow> \<forall>y \<in> set (x # xs). P y" by simp

lemma admit_nil: "2 \<le> length xs \<Longrightarrow> guard_admits xs []"
  unfolding guard_admits_def by simp

lemma admit_cons:
  "t_pack a b c \<in> set bk \<Longrightarrow> guard_admits (b # c # xs) g \<Longrightarrow>
    guard_admits (a # b # c # xs) (bk # g)"
  unfolding guard_admits_def word_triple_def by (auto simp: All_less_Suc2)

lemma ng_pair_skip:
  "p mod 100 = m1 \<Longrightarrow> t div 10 = m2 \<Longrightarrow> m1 \<noteq> m2 \<Longrightarrow>
    p < 1000 \<longrightarrow> p mod 100 = t div 10 \<longrightarrow> ng_step (decimal_double_bit (t_d0 p)) t \<in> set b'"
  by simp

lemma ng_pair_hit:
  "decimal_double_bit (t_d0 p) = c \<Longrightarrow> ng_step c t = t' \<Longrightarrow> t' \<in> set b' \<Longrightarrow>
    p < 1000 \<longrightarrow> p mod 100 = t div 10 \<longrightarrow> ng_step (decimal_double_bit (t_d0 p)) t \<in> set b'"
  by simp

lemma gr_pair_skip:
  "q div 10 = m1 \<Longrightarrow> t mod 100 = m2 \<Longrightarrow> m1 \<noteq> m2 \<Longrightarrow>
    q < 1000 \<longrightarrow> q div 10 = t mod 100 \<longrightarrow> gr_step t (decimal_double_bit (t_d2 q)) \<in> set b'"
  by simp

lemma gr_pair_hit:
  "decimal_double_bit (t_d2 q) = c \<Longrightarrow> gr_step t c = t' \<Longrightarrow> t' \<in> set b' \<Longrightarrow>
    q < 1000 \<longrightarrow> q div 10 = t mod 100 \<longrightarrow> gr_step t (decimal_double_bit (t_d2 q)) \<in> set b'"
  by simp

lemma conjI3: "A \<Longrightarrow> B \<Longrightarrow> C \<Longrightarrow> A \<and> B \<and> C" by blast

ML \<open>
  val checked = @{thms m_rev3_nil0 m_rev3_nil1 m_rev3_cons_step
    e_rev3_nil0 e_rev3_nil1 e_rev3_cons_step pad_init_one pad_even_step
    pad_odd_step pad_pair_step pad_drop0_even pad_drop0_odd
    reflected_trim_low_last double_nonzero_edges anchor_from_pad_equiv
    guard_reaches_zero guard_reaches_step_ng guard_reaches_step_gr
    guard_reaches_iterate_cycles guard_reaches_all_future
    mem_here mem_there sub_nil sub_cons guard_subset_nil guard_subset_cons
    ng_rows_nil ng_rows_cons guard_ng_from_rows
    gr_rows_nil gr_rows_single gr_rows_cons2 guard_gr0_from_rows
    gr1_rows_single gr1_rows_cons2 guard_gr1_from_rows
    guard_reads_zero guard_reads_suc ball_nil ball_cons admit_nil admit_cons
    ng_pair_skip ng_pair_hit gr_pair_skip gr_pair_hit conjI3};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then ()
    else error "Double_Reverse_Guard_Rules depends on an oracle or skipped proof";
\<close>

end
