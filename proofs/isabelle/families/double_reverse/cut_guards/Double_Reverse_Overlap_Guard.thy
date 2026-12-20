theory Double_Reverse_Overlap_Guard
  imports Double_Reverse_Temporal_Core.Double_Reverse_Reflected_Physical
    Double_Reverse_Temporal_Core.Double_Reverse_Decimal_Arithmetic
    Shared_Carry_Dynamics.Shared_Decimal_Reversal
begin

text \<open>Reusable finite two-sided three-digit overlap-guard checker for
\<open>double_reverse_T n = 2 * decimal_reverse n\<close>, plus packed base-1000
alternating M/E step primitives for zero-oracle anchor replay.\<close>

section \<open>Packed three-digit base-1000 M/E steps\<close>

definition decode_b3 :: "nat \<Rightarrow> nat list" where
  "decode_b3 b = [b mod 10, (b div 10) mod 10, b div 100]"

definition decode_b3_list :: "nat list \<Rightarrow> nat list" where
  "decode_b3_list bs = concat (map decode_b3 bs)"

definition e_step3 :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "e_step3 c b =
    (let s = 2 * decimal_reverse_block3 b + c
     in (decimal_reverse_block3 (s mod 1000), s div 1000))"

fun m_rev3 :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "m_rev3 c [] acc = (if c = 0 then acc else c # acc)"
| "m_rev3 c (b # bs) acc =
    (let s = 2 * b + c in m_rev3 (s div 1000) bs ((s mod 1000) # acc))"

fun e_rev3 :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "e_rev3 c [] acc = (if c = 0 then acc else (100 * c) # acc)"
| "e_rev3 c (b # bs) acc =
    (let r = e_step3 c b in e_rev3 (snd r) bs (fst r # acc))"

definition reflected_strip :: "nat list \<Rightarrow> nat list" where
  "reflected_strip xs = reflected_trim_low (reflected_trim_high xs)"

lemma decode_b3_decimal:
  assumes "b < 1000"
  shows "reflected_decimal (decode_b3 b)"
  using assms unfolding decode_b3_def by (simp; presburger)

lemma decode_b3_list_decimal:
  "list_all (\<lambda>b. b < 1000) bs \<Longrightarrow> reflected_decimal (decode_b3_list bs)"
  by (induction bs) (simp_all add: decode_b3_list_def decode_b3_decimal)

lemma decode_b3_list_append:
  "decode_b3_list (xs @ ys) = decode_b3_list xs @ decode_b3_list ys"
  by (simp add: decode_b3_list_def)

lemma decimal_lsd_value_decode_b3:
  assumes "b < 1000"
  shows "decimal_lsd_value (decode_b3 b) = b"
proof -
  have h1: "b div 10 * 10 + b mod 10 = b" by simp
  have d: "b div 10 div 10 = b div 100" by (simp add: div_mult2_eq[symmetric])
  have h2: "b div 100 * 10 + (b div 10) mod 10 = b div 10"
    using div_mult_mod_eq[of "b div 10" 10] by (simp add: d[symmetric] mult.commute)
  show ?thesis unfolding decode_b3_def using h1 h2 by (simp; linarith)
qed

lemma decode_b3_pack:
  assumes "d0 < 10" "d1 < 10" "d2 < 10"
  shows "decode_b3 (d0 + 10 * d1 + 100 * d2) = [d0, d1, d2]"
proof -
  let ?v = "d0 + 10 * d1 + 100 * d2"
  have e1: "?v = 10 * (d1 + 10 * d2) + d0" by simp
  have e2: "d1 + 10 * d2 = 10 * d2 + d1" by simp
  have e3: "?v = 100 * d2 + (d0 + 10 * d1)" by simp
  have b1: "d0 + 10 * d1 < 100" using assms by linarith
  have m0: "?v mod 10 = d0" by (rule decimal_nat_mod_from_decomposition[OF e1 assms(1)])
  have q0: "?v div 10 = d1 + 10 * d2" by (rule decimal_nat_div_from_decomposition[OF e1 assms(1)])
  have m1: "(d1 + 10 * d2) mod 10 = d1" by (rule decimal_nat_mod_from_decomposition[OF e2 assms(2)])
  have q2: "?v div 100 = d2" by (rule decimal_nat_div_from_decomposition[OF e3 b1])
  show ?thesis unfolding decode_b3_def using m0 q0 m1 q2 by simp
qed

lemma decode_b3_rev_block:
  assumes "b < 1000"
  shows "rev (decode_b3 b) = decode_b3 (decimal_reverse_block3 b)"
proof -
  define d0 d1 d2 where "d0 = b mod 10" and "d1 = (b div 10) mod 10" and "d2 = b div 100"
  have bd: "d0 < 10" "d1 < 10" "d2 < 10" using assms unfolding d0_def d1_def d2_def by auto
  have rb: "decimal_reverse_block3 b = d2 + 10 * d1 + 100 * d0"
    using bd unfolding decimal_reverse_block3_def d0_def d1_def d2_def by simp
  show ?thesis unfolding rb decode_b3_pack[OF bd(3) bd(2) bd(1)]
    by (simp add: decode_b3_def d0_def[symmetric] d1_def[symmetric] d2_def[symmetric])
qed

lemma decimal_block_run_step3:
  assumes b: "b < 1000" and c: "c < 2"
  shows "decimal_block_run 2 (decode_b3 b) c =
    (decode_b3 ((2 * b + c) mod 1000), (2 * b + c) div 1000)"
proof -
  define d0 d1 d2 where "d0 = b mod 10" and "d1 = (b div 10) mod 10" and "d2 = b div 100"
  have bd: "d0 < 10" "d1 < 10" "d2 < 10" using b unfolding d0_def d1_def d2_def by auto
  have beq: "b = d0 + 10 * d1 + 100 * d2"
    using decimal_lsd_value_decode_b3[OF b] unfolding decode_b3_def d0_def d1_def d2_def by simp
  define e0 c1 where "e0 = (2 * d0 + c) mod 10" and "c1 = (2 * d0 + c) div 10"
  define e1 c2 where "e1 = (2 * d1 + c1) mod 10" and "c2 = (2 * d1 + c1) div 10"
  define e2 c3 where "e2 = (2 * d2 + c2) mod 10" and "c3 = (2 * d2 + c2) div 10"
  have eb: "e0 < 10" "e1 < 10" "e2 < 10" unfolding e0_def e1_def e2_def by simp_all
  have s0: "2 * d0 + c = e0 + 10 * c1" unfolding e0_def c1_def by simp
  have s1: "2 * d1 + c1 = e1 + 10 * c2" unfolding e1_def c2_def by simp
  have s2: "2 * d2 + c2 = e2 + 10 * c3" unfolding e2_def c3_def by simp
  have total: "2 * b + c = 1000 * c3 + (e0 + 10 * e1 + 100 * e2)"
    using beq s0 s1 s2 by simp
  have rem_lt: "e0 + 10 * e1 + 100 * e2 < 1000" using eb by arith
  have m_eq: "(2 * b + c) mod 1000 = e0 + 10 * e1 + 100 * e2"
    by (rule decimal_nat_mod_from_decomposition[OF total rem_lt])
  have d_eq: "(2 * b + c) div 1000 = c3"
    by (rule decimal_nat_div_from_decomposition[OF total rem_lt])
  have dec_eq: "decode_b3 (e0 + 10 * e1 + 100 * e2) = [e0, e1, e2]"
    by (rule decode_b3_pack[OF eb])
  have run_eq: "decimal_block_run 2 [d0, d1, d2] c = ([e0, e1, e2], c3)"
    unfolding decimal_block_run_def e0_def c1_def e1_def c2_def e2_def c3_def
    by (simp add: Let_def)
  show ?thesis
    using run_eq m_eq d_eq dec_eq
    by (simp add: decode_b3_def d0_def[symmetric] d1_def[symmetric] d2_def[symmetric])
qed

lemma m_rev3_exact:
  assumes bs: "list_all (\<lambda>b. b < 1000) bs" and acc: "list_all (\<lambda>b. b < 1000) acc"
    and c: "c < 2"
  shows "list_all (\<lambda>b. b < 1000) (m_rev3 c bs acc) \<and>
    reflected_pad_equiv (decode_b3_list (rev (m_rev3 c bs acc)))
      (decode_b3_list (rev acc) @
        fst (decimal_block_run 2 (decode_b3_list bs) c) @
        [snd (decimal_block_run 2 (decode_b3_list bs) c)])"
  using bs acc c
proof (induction bs arbitrary: c acc)
  case Nil
  have ad: "reflected_decimal (decode_b3_list (rev acc))"
    using Nil.prems(2) by (simp add: decode_b3_list_decimal)
  show ?case
  proof (cases "c = 0")
    case True
    have h: "reflected_pad_equiv (decode_b3_list (rev acc) @ [0]) (decode_b3_list (rev acc))"
      by (rule reflected_pad_equiv.high[OF ad])
    show ?thesis using Nil.prems(2) True reflected_pad_equiv.symmetric[OF h]
      by (simp add: decode_b3_list_def decimal_block_run_def)
  next
    case False
    have c1: "c = 1" using Nil.prems(3) False by arith
    have ad1: "reflected_decimal (decode_b3_list (rev acc) @ [1])"
      using ad by simp
    have ad10: "reflected_decimal ((decode_b3_list (rev acc) @ [1]) @ [0])"
      using ad1 by simp
    have h1: "reflected_pad_equiv ((decode_b3_list (rev acc) @ [1]) @ [0])
        (decode_b3_list (rev acc) @ [1])"
      by (rule reflected_pad_equiv.high[OF ad1])
    have h2: "reflected_pad_equiv (((decode_b3_list (rev acc) @ [1]) @ [0]) @ [0])
        ((decode_b3_list (rev acc) @ [1]) @ [0])"
      by (rule reflected_pad_equiv.high[OF ad10])
    show ?thesis using Nil.prems(2) c1 reflected_pad_equiv.compose[OF h2 h1]
      by (simp add: decode_b3_list_def decode_b3_def decimal_block_run_def)
  qed
next
  case (Cons b bs)
  have hb: "b < 1000" and hbs: "list_all (\<lambda>b. b < 1000) bs"
    using Cons.prems(1) by simp_all
  let ?b' = "(2 * b + c) mod 1000"
  let ?c' = "(2 * b + c) div 1000"
  have hb': "?b' < 1000" by simp
  have hc': "?c' < 2" using hb Cons.prems(3) by simp
  have hacc': "list_all (\<lambda>b. b < 1000) (?b' # acc)"
    using hb' Cons.prems(2) by simp
  note ih = Cons.IH[OF hbs hacc' hc']
  have step: "decimal_block_run 2 (decode_b3 b) c = (decode_b3 ?b', ?c')"
    by (rule decimal_block_run_step3[OF hb Cons.prems(3)])
  have run_cons: "decimal_block_run 2 (decode_b3_list (b # bs)) c =
      (decode_b3 ?b' @ fst (decimal_block_run 2 (decode_b3_list bs) ?c'),
       snd (decimal_block_run 2 (decode_b3_list bs) ?c'))"
    by (simp add: decode_b3_list_def decimal_block_run_append step Let_def)
  show ?case using ih run_cons by (simp add: Let_def decode_b3_list_def)
qed

lemma decimal_reverse_block3_lt: "decimal_reverse_block3 x < 1000"
  unfolding decimal_reverse_block3_def
  by (simp add: mod_less_divisor)

lemma e_rev3_pad_equiv:
  assumes bs: "list_all (\<lambda>b. b < 1000) bs" and acc: "list_all (\<lambda>b. b < 1000) acc"
    and c: "c < 2"
  shows "list_all (\<lambda>b. b < 1000) (e_rev3 c bs acc) \<and>
    reflected_pad_equiv (decode_b3_list (e_rev3 c bs acc))
      ((snd (decimal_block_run 2 (rev (decode_b3_list (rev bs))) c) #
        rev (fst (decimal_block_run 2 (rev (decode_b3_list (rev bs))) c))) @
       decode_b3_list acc)"
  using bs acc c
proof (induction bs arbitrary: c acc)
  case Nil
  have ad: "reflected_decimal (decode_b3_list acc)"
    using Nil.prems(2) by (simp add: decode_b3_list_decimal)
  show ?case
  proof (cases "c = 0")
    case True
    have l: "reflected_pad_equiv (0 # decode_b3_list acc) (decode_b3_list acc)"
      by (rule reflected_pad_equiv.low[OF ad])
    show ?thesis using Nil.prems(2) True reflected_pad_equiv.symmetric[OF l]
      by (simp add: decode_b3_list_def decimal_block_run_def)
  next
    case False
    have c1: "c = 1" using Nil.prems(3) False by arith
    have ad1: "reflected_decimal (1 # decode_b3_list acc)" using ad by simp
    have ad01: "reflected_decimal (0 # 1 # decode_b3_list acc)" using ad1 by simp
    have l1: "reflected_pad_equiv (0 # 1 # decode_b3_list acc) (1 # decode_b3_list acc)"
      by (rule reflected_pad_equiv.low[OF ad1])
    have l2: "reflected_pad_equiv (0 # 0 # 1 # decode_b3_list acc) (0 # 1 # decode_b3_list acc)"
      by (rule reflected_pad_equiv.low[OF ad01])
    show ?thesis using Nil.prems(2) c1 reflected_pad_equiv.compose[OF l2 l1]
      by (simp add: decode_b3_list_def decode_b3_def decimal_block_run_def)
  qed
next
  case (Cons b bs)
  have hb: "b < 1000" and hbs: "list_all (\<lambda>b. b < 1000) bs"
    using Cons.prems(1) by simp_all
  let ?rb = "decimal_reverse_block3 b"
  have hrb: "?rb < 1000" by (rule decimal_reverse_block3_lt)
  let ?b' = "decimal_reverse_block3 ((2 * ?rb + c) mod 1000)"
  let ?c' = "(2 * ?rb + c) div 1000"
  have hb': "?b' < 1000" by (rule decimal_reverse_block3_lt)
  have hc': "?c' < 2" using hrb Cons.prems(3) by simp
  have hacc': "list_all (\<lambda>b. b < 1000) (?b' # acc)"
    using hb' Cons.prems(2) by simp
  note ih = Cons.IH[OF hbs hacc' hc']
  have rb_eq: "rev (decode_b3 b) = decode_b3 ?rb"
    by (rule decode_b3_rev_block[OF hb])
  have rb'_eq: "rev (decode_b3 ((2 * ?rb + c) mod 1000)) = decode_b3 ?b'"
    by (rule decode_b3_rev_block) simp
  have step: "decimal_block_run 2 (decode_b3 ?rb) c =
      (decode_b3 ((2 * ?rb + c) mod 1000), ?c')"
    by (rule decimal_block_run_step3[OF hrb Cons.prems(3)])
  have rev_dec: "rev (decode_b3_list (rev (b # bs))) =
      decode_b3 ?rb @ rev (decode_b3_list (rev bs))"
    by (simp add: decode_b3_list_def rev_concat rev_map rb_eq)
  have run_cons: "decimal_block_run 2 (rev (decode_b3_list (rev (b # bs)))) c =
      (decode_b3 ((2 * ?rb + c) mod 1000) @
        fst (decimal_block_run 2 (rev (decode_b3_list (rev bs))) ?c'),
       snd (decimal_block_run 2 (rev (decode_b3_list (rev bs))) ?c'))"
    by (simp only: rev_dec decimal_block_run_append step Let_def prod.simps fst_conv snd_conv)
  show ?case using ih run_cons rb'_eq
    by (simp add: e_step3_def Let_def decode_b3_list_def)
qed

lemma m_rev3_pad_step:
  assumes bs: "list_all (\<lambda>b. b < 1000) bs"
    and eq: "reflected_pad_equiv (decode_b3_list bs) w"
  shows "list_all (\<lambda>b. b < 1000) (m_rev3 0 bs []) \<and>
    reflected_pad_equiv (decode_b3_list (rev (m_rev3 0 bs [])))
      (reflected_padded_multiply 2 w)"
proof -
  note ex = m_rev3_exact[OF bs, of "[]" 0]
  have two: "(2::nat) = 2 \<or> 2 = 5" by simp
  have mul: "reflected_pad_equiv (reflected_padded_multiply 2 (decode_b3_list bs))
      (reflected_padded_multiply 2 w)"
    by (rule reflected_pad_multiply[OF two eq])
  show ?thesis using ex reflected_pad_equiv.compose[OF _ mul]
    by (simp add: decode_b3_list_def reflected_padded_multiply_def Let_def)
qed

lemma e_rev3_pad_step:
  assumes bs: "list_all (\<lambda>b. b < 1000) bs"
    and eq: "reflected_pad_equiv (decode_b3_list (rev bs)) w"
  shows "list_all (\<lambda>b. b < 1000) (e_rev3 0 bs []) \<and>
    reflected_pad_equiv (decode_b3_list (e_rev3 0 bs []))
      (reflected_padded_E 2 w)"
proof -
  note ex = e_rev3_pad_equiv[OF bs, of "[]" 0]
  have two: "(2::nat) = 2 \<or> 2 = 5" by simp
  have pe: "reflected_pad_equiv (reflected_padded_E 2 (decode_b3_list (rev bs)))
      (reflected_padded_E 2 w)"
    by (rule reflected_pad_E[OF two eq])
  show ?thesis using ex reflected_pad_equiv.compose[OF _ pe]
    by (simp add: decode_b3_list_def reflected_padded_E_def
        reflected_padded_multiply_def Let_def)
qed

lemma decode_b3_drop_zero_head:
  assumes "list_all (\<lambda>b. b < 1000) bs"
  shows "reflected_pad_equiv (decode_b3_list (0 # bs)) (decode_b3_list bs)"
proof -
  have d: "reflected_decimal (decode_b3_list bs)"
    by (rule decode_b3_list_decimal[OF assms])
  have l1: "reflected_pad_equiv (0 # decode_b3_list bs) (decode_b3_list bs)"
    by (rule reflected_pad_equiv.low[OF d])
  have l2: "reflected_pad_equiv (0 # 0 # decode_b3_list bs) (0 # decode_b3_list bs)"
    using d by (intro reflected_pad_equiv.low) simp
  have l3: "reflected_pad_equiv (0 # 0 # 0 # decode_b3_list bs) (0 # 0 # decode_b3_list bs)"
    using d by (intro reflected_pad_equiv.low) simp
  show ?thesis using reflected_pad_equiv.compose[OF l3 reflected_pad_equiv.compose[OF l2 l1]]
    by (simp add: decode_b3_list_def decode_b3_def)
qed

lemma trim_high_last_pos:
  assumes "reflected_trim_high xs = xs" "xs \<noteq> []"
  shows "0 < last xs"
proof -
  have "dropWhile ((=) 0) (rev xs) = rev xs"
    using arg_cong[where f=rev, OF assms(1)] by (simp add: reflected_trim_high_def)
  then show ?thesis using assms(2) by (simp add: dropWhile_eq_self_iff hd_rev)
qed

lemma reflected_pad_equiv_strip:
  assumes "reflected_pad_equiv x y"
  shows "reflected_strip x = reflected_strip y"
  using assms
proof (induction rule: reflected_pad_equiv.induct)
  case (low x)
  have z: "\<forall>y \<in> set x. 0 = y \<Longrightarrow> dropWhile ((=) 0) (rev x @ [0]) = []"
    by (auto simp: dropWhile_eq_Nil_conv)
  show ?case unfolding reflected_strip_def reflected_trim_low_def reflected_trim_high_def
  proof (cases "dropWhile ((=) 0) (rev x) = []")
    case True
    have all0: "\<forall>y \<in> set x. 0 = y" using True by (auto simp: dropWhile_eq_Nil_conv)
    show "dropWhile ((=) 0) (rev (dropWhile ((=) 0) (rev (0 # x)))) =
        dropWhile ((=) 0) (rev (dropWhile ((=) 0) (rev x)))"
      by (simp add: True z[OF all0])
  next
    case False
    obtain y where y1: "y \<in> set (rev x)" and y2: "(0::nat) \<noteq> y"
      using False by (auto simp: dropWhile_eq_Nil_conv)
    have ap: "dropWhile ((=) (0::nat)) (rev x @ [0]) = dropWhile ((=) 0) (rev x) @ [0]"
      using dropWhile_append1[OF y1, of "(=) 0" "[0]"] y2 by simp
    show "dropWhile ((=) 0) (rev (dropWhile ((=) 0) (rev (0 # x)))) =
        dropWhile ((=) 0) (rev (dropWhile ((=) 0) (rev x)))"
      by (simp add: ap)
  qed
qed (auto simp: reflected_strip_def reflected_trim_low_def reflected_trim_high_def)

lemma reflected_strip_canonical:
  assumes "xs \<noteq> []" "hd xs \<noteq> 0" "last xs \<noteq> 0"
  shows "reflected_strip xs = xs"
proof -
  have r1: "dropWhile ((=) 0) (rev xs) = rev xs"
    using assms(1,3) by (simp add: dropWhile_eq_self_iff hd_rev)
  have r2: "dropWhile ((=) 0) xs = xs"
    using assms(1,2) by (simp add: dropWhile_eq_self_iff)
  show ?thesis unfolding reflected_strip_def reflected_trim_low_def reflected_trim_high_def
    by (simp add: r1 r2)
qed

section \<open>Finite two-sided three-digit overlap guard\<close>

definition t_d0 :: "nat \<Rightarrow> nat" where "t_d0 t = t div 100"
definition t_d1 :: "nat \<Rightarrow> nat" where "t_d1 t = (t div 10) mod 10"
definition t_d2 :: "nat \<Rightarrow> nat" where "t_d2 t = t mod 10"
definition t_pack :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "t_pack a b c = 100 * a + 10 * b + c"
definition t_carry :: "nat \<Rightarrow> nat" where
  "t_carry d = (if d < 5 then 0 else 1)"

definition ng_step :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ng_step c t = t_pack
    ((2 * t_d0 t + c) mod 10)
    ((2 * t_d1 t + t_carry (t_d0 t)) mod 10)
    ((2 * t_d2 t + t_carry (t_d1 t)) mod 10)"

definition gr_step :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gr_step t c = t_pack
    ((2 * t_d0 t + t_carry (t_d1 t)) mod 10)
    ((2 * t_d1 t + t_carry (t_d2 t)) mod 10)
    ((2 * t_d2 t + c) mod 10)"

definition gr_birth :: "nat \<Rightarrow> nat" where
  "gr_birth t = t_pack 1
    ((2 * t_d0 t + t_carry (t_d1 t)) mod 10)
    ((2 * t_d1 t + t_carry (t_d2 t)) mod 10)"

definition word_triple :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "word_triple xs i = t_pack (xs ! i) (xs ! (i + 1)) (xs ! (i + 2))"

definition guard_admits :: "nat list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "guard_admits xs g \<longleftrightarrow>
    length g + 2 \<le> length xs \<and>
    (\<forall>i < length g. word_triple xs i \<in> set (g ! i))"

definition guard_ng_sound :: "nat list list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "guard_ng_sound g g' \<longleftrightarrow>
    length g' = length g \<and>
    (\<forall>i < length g. \<forall>t \<in> set (g ! i).
      t < 1000 \<and>
      (if i = 0 then ng_step 0 t \<in> set (g' ! 0)
       else \<forall>p \<in> set (g ! (i - 1)). p < 1000 \<longrightarrow> p mod 100 = t div 10 \<longrightarrow>
         ng_step (t_carry (t_d0 p)) t \<in> set (g' ! i)))"

definition guard_gr_sound :: "nat \<Rightarrow> nat list list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "guard_gr_sound birth g g' \<longleftrightarrow>
    length g' = length g \<and> (birth = 0 \<or> birth = 1) \<and> g \<noteq> [] \<and>
    (\<forall>t \<in> set (g ! 0). 100 \<le> t \<and> t < 1000 \<and> t_carry (t_d0 t) = birth) \<and>
    (birth = 1 \<longrightarrow> (\<forall>t \<in> set (g ! 0). gr_birth t \<in> set (g' ! 0))) \<and>
    (\<forall>j < length g - birth. \<forall>t \<in> set (g ! j).
      t < 1000 \<and>
      (if Suc j < length g then
         \<forall>q \<in> set (g ! Suc j). q < 1000 \<longrightarrow> q div 10 = t mod 100 \<longrightarrow>
           gr_step t (t_carry (t_d2 q)) \<in> set (g' ! (j + birth))
       else gr_step t 0 \<in> set (g' ! (j + birth)) \<and>
            gr_step t 1 \<in> set (g' ! (j + birth))))"

definition guard_subset :: "nat list list \<Rightarrow> nat list list \<Rightarrow> bool" where
  "guard_subset g1 g2 \<longleftrightarrow>
    length g1 = length g2 \<and> (\<forall>i < length g1. set (g1 ! i) \<subseteq> set (g2 ! i))"

definition guard_reads_digit :: "nat list list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "guard_reads_digit g idx d \<longleftrightarrow>
    idx < length g \<and> (\<forall>t \<in> set (g ! idx). t_d0 t = d)"

lemma t_carry_div10:
  assumes "x < 10" "c < 2"
  shows "(2 * x + c) div 10 = t_carry x" "(2 * x + c) div 10 < 2"
proof -
  have "2 * x + c < 20" using assms by linarith
  show "(2 * x + c) div 10 = t_carry x"
  proof (cases "x < 5")
    case True
    then have "2 * x + c < 10" using assms(2) by linarith
    then show ?thesis using True unfolding t_carry_def by (simp add: div_nat_eqI)
  next
    case False
    then have "10 \<le> 2 * x + c" by linarith
    then show ?thesis using False \<open>2 * x + c < 20\<close> unfolding t_carry_def
      by (auto intro!: div_nat_eqI)
  qed
  then show "(2 * x + c) div 10 < 2" unfolding t_carry_def by simp
qed

lemma decimal_block_run_nth:
  assumes dec: "reflected_decimal xs" and c: "c < 2" and i: "i < length xs"
  shows "fst (decimal_block_run 2 xs c) ! i =
    (2 * xs ! i + (if i = 0 then c else t_carry (xs ! (i - 1)))) mod 10"
  using dec c i
proof (induction xs arbitrary: c i)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have hx: "x < 10" and hxs: "reflected_decimal xs" using Cons.prems(1) by simp_all
  have nc: "(2 * x + c) div 10 = t_carry x"
    by (rule t_carry_div10(1)[OF hx Cons.prems(2)])
  show ?case
  proof (cases i)
    case 0
    then show ?thesis by (simp add: decimal_block_run_def Let_def split: prod.splits)
  next
    case (Suc k)
    have hk: "k < length xs" using Cons.prems(3) Suc by simp
    have nc_lt: "(2 * x + c) div 10 < 2"
      by (rule t_carry_div10(2)[OF hx Cons.prems(2)])
    show ?thesis using Cons.IH[OF hxs nc_lt hk] Suc nc
      by (auto simp: decimal_block_run_def Let_def split: prod.splits nat.splits)
  qed
qed

lemma decimal_block_run_snd:
  assumes dec: "reflected_decimal xs" and c: "c < 2" and ne: "xs \<noteq> []"
  shows "snd (decimal_block_run 2 xs c) = t_carry (last xs)"
  using dec c ne
proof (induction xs arbitrary: c)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have hx: "x < 10" and hxs: "reflected_decimal xs" using Cons.prems(1) by simp_all
  have nc: "(2 * x + c) div 10 = t_carry x"
    by (rule t_carry_div10(1)[OF hx Cons.prems(2)])
  show ?case
  proof (cases xs)
    case Nil
    then show ?thesis using nc by (simp add: decimal_block_run_def Let_def)
  next
    case (Cons y ys)
    have nc_lt: "(2 * x + c) div 10 < 2"
      by (rule t_carry_div10(2)[OF hx Cons.prems(2)])
    have ne_xs: "xs \<noteq> []" using Cons by simp
    show ?thesis using Cons.IH[OF hxs nc_lt ne_xs] ne_xs
      by (auto simp: decimal_block_run_def Let_def split: prod.splits)
  qed
qed

lemma word_triple_unpack:
  assumes "a < 10" "b < 10" "c < 10"
  shows "t_pack a b c < 1000" "t_d0 (t_pack a b c) = a"
    "t_d1 (t_pack a b c) = b" "t_d2 (t_pack a b c) = c"
    "t_pack a b c div 10 = 10 * a + b" "t_pack a b c mod 100 = 10 * b + c"
proof -
  have e1: "t_pack a b c = 10 * (10 * a + b) + c" unfolding t_pack_def by simp
  have e2: "10 * a + b = 10 * a + b" by simp
  have e3: "t_pack a b c = 100 * a + (10 * b + c)" unfolding t_pack_def by simp
  have b1: "10 * b + c < 100" using assms by linarith
  show "t_pack a b c < 1000" using assms unfolding t_pack_def by linarith
  show "t_d0 (t_pack a b c) = a"
    unfolding t_d0_def by (rule decimal_nat_div_from_decomposition[OF e3 b1])
  show "t_pack a b c div 10 = 10 * a + b"
    by (rule decimal_nat_div_from_decomposition[OF e1 assms(3)])
  show "t_d1 (t_pack a b c) = b"
    unfolding t_d1_def using \<open>t_pack a b c div 10 = 10 * a + b\<close> assms(2)
    by (simp add: decimal_nat_mod_from_decomposition[OF refl])
  show "t_d2 (t_pack a b c) = c"
    unfolding t_d2_def by (rule decimal_nat_mod_from_decomposition[OF e1 assms(3)])
  show "t_pack a b c mod 100 = 10 * b + c"
    by (rule decimal_nat_mod_from_decomposition[OF e3 b1])
qed

lemma dec_nth: "reflected_decimal xs \<Longrightarrow> i < length xs \<Longrightarrow> xs ! i < 10"
  by (simp add: list_all_length)

lemma dec_nth3:
  assumes "reflected_decimal xs" "i + 2 < length xs"
  shows "xs ! i < 10" "xs ! (i + 1) < 10" "xs ! (i + 2) < 10"
proof -
  have b0: "i < length xs" and b1: "i + 1 < length xs" using assms(2) by linarith+
  show "xs ! i < 10" using dec_nth[OF assms(1) b0] .
  show "xs ! (i + 1) < 10" using dec_nth[OF assms(1) b1] .
  show "xs ! (i + 2) < 10" using dec_nth[OF assms(1) assms(2)] .
qed

lemma guard_two_sided_step:
  assumes dec: "reflected_decimal w" and ne: "w \<noteq> []"
    and adm_ng: "guard_admits (rev w) g_ng"
    and adm_gr: "guard_admits w g_gr"
    and snd_ng: "guard_ng_sound g_ng g_ng'"
    and snd_gr: "guard_gr_sound birth g_gr g_gr'"
  shows "reflected_decimal (reflected_physical_word 2 w) \<and>
    reflected_physical_word 2 w \<noteq> [] \<and>
    last (reflected_physical_word 2 w) > 0 \<and>
    length (reflected_physical_word 2 w) = length w + birth \<and>
    guard_admits (reflected_physical_word 2 w) g_ng' \<and>
    guard_admits (rev (reflected_physical_word 2 w)) g_gr'"
proof -
  let ?rw = "rev w"
  let ?res = "decimal_block_run 2 ?rw 0"
  let ?body = "fst ?res"
  let ?out = "snd ?res"
  let ?w' = "reflected_physical_word 2 w"
  have rdec: "reflected_decimal ?rw" using dec by (simp add: list_all_iff)
  have rne: "?rw \<noteq> []" using ne by simp
  have blen: "length ?body = length w"
    using reflected_digit_pass_length[of 2 ?rw 0] by simp
  have bdec: "reflected_decimal ?body"
    by (rule reflected_digit_pass_decimal[of 2 ?rw 0])
  have b0_lt: "0 < length g_gr" using snd_gr unfolding guard_gr_sound_def by simp
  have w_ge3: "3 \<le> length w" using adm_gr b0_lt unfolding guard_admits_def by arith
  have t0_in: "word_triple w 0 \<in> set (g_gr ! 0)"
    using adm_gr b0_lt unfolding guard_admits_def by simp
  have w0_lt3: "0 + 2 < length w" using w_ge3 by linarith
  note d012 = dec_nth3[OF dec w0_lt3]
  have d0_lt: "w ! 0 < 10" and d1_lt: "w ! 1 < 10" and d2_lt: "w ! 2 < 10"
    using d012 by (simp_all add: numeral_2_eq_2)
  have t0_prop: "100 \<le> word_triple w 0 \<and> word_triple w 0 < 1000 \<and>
      t_carry (t_d0 (word_triple w 0)) = birth"
    using snd_gr t0_in unfolding guard_gr_sound_def by simp
  have w0_pos: "0 < w ! 0"
  proof -
    have h: "100 \<le> 100 * w ! 0 + 10 * w ! 1 + w ! 2"
      using t0_prop[THEN conjunct1] unfolding word_triple_def t_pack_def by (simp add: numeral_2_eq_2)
    show ?thesis using h d1_lt d2_lt by linarith
  qed
  have w0_carry: "t_carry (w ! 0) = birth"
    using t0_prop word_triple_unpack(2)[OF d0_lt d1_lt d2_lt]
    unfolding word_triple_def by (simp add: numeral_2_eq_2)
  have out_eq: "?out = birth"
    using decimal_block_run_snd[OF rdec _ rne, of 0] w0_carry
    by (simp add: last_rev hd_conv_nth[OF ne])
  have w'_eq: "?w' = (if birth = 0 then ?body else ?body @ [1])"
  proof (cases "birth = 0")
    case True
    have w0_small: "w ! 0 < 5" using w0_carry True unfolding t_carry_def by (simp split: if_splits)
    have idx: "length w - 1 < length ?rw" using ne by simp
    have rw_last: "?rw ! (length w - 1) = w ! 0" using ne by (simp add: rev_nth)
    have eq: "?body ! (length w - 1) =
        (2 * w ! 0 + (if length w - 1 = 0 then 0 else t_carry (?rw ! (length w - 2)))) mod 10"
      using decimal_block_run_nth[OF rdec _ idx, of 0] rw_last by (simp add: numeral_2_eq_2)
    let ?cv = "if length w - 1 = 0 then 0 else t_carry (?rw ! (length w - 2))"
    have c_lt: "?cv < 2" unfolding t_carry_def by simp
    have sum_pos: "0 < 2 * w ! 0 + ?cv" and sum_lt: "2 * w ! 0 + ?cv < 10"
      using w0_pos w0_small c_lt by linarith+
    have bne: "?body \<noteq> []" using blen ne by auto
    have last_pos: "last ?body \<noteq> 0"
      using eq sum_pos mod_less[OF sum_lt] blen bne by (simp add: last_conv_nth)
    have dw: "dropWhile ((=) (0::nat)) (rev ?body) = rev ?body"
    proof -
      obtain h t where ht: "rev ?body = h # t" using bne by (cases "rev ?body") auto
      have "h \<noteq> 0" using arg_cong[where f=hd, OF ht] hd_rev[of ?body] last_pos by simp
      then show ?thesis by (simp add: ht)
    qed
    show ?thesis using True out_eq dw
      by (simp add: reflected_physical_word_def reflected_trim_high_def
          reflected_padded_multiply_def Let_def)
  next
    case False
    have b1: "birth = 1" using snd_gr False unfolding guard_gr_sound_def by simp
    show ?thesis using b1 out_eq
      by (simp add: reflected_physical_word_def reflected_trim_high_def
          reflected_padded_multiply_def Let_def)
  qed
  have w'_len: "length ?w' = length w + birth"
    using w'_eq blen snd_gr unfolding guard_gr_sound_def by auto
  have w'_dec: "reflected_decimal ?w'"
    using w'_eq bdec by simp
  have w'_ne: "?w' \<noteq> []" using w'_len w_ge3 by auto
  have w'_last: "0 < last ?w'"
  proof -
    have "reflected_trim_high ?w' = ?w'"
      by (simp add: reflected_physical_word_def reflected_trim_high_def)
    then show ?thesis using w'_ne by (rule trim_high_last_pos)
  qed
  have w'_nth_body: "\<And>k. k < length w \<Longrightarrow> ?w' ! k =
      (2 * ?rw ! k + (if k = 0 then 0 else t_carry (?rw ! (k - 1)))) mod 10"
  proof -
    fix k assume hk: "k < length w"
    have "?w' ! k = ?body ! k" using w'_eq blen hk by (simp add: nth_append)
    also have "... = (2 * ?rw ! k + (if k = 0 then 0 else t_carry (?rw ! (k - 1)))) mod 10"
      by (rule decimal_block_run_nth[OF rdec _ ]) (use hk in simp_all)
    finally show "?w' ! k =
        (2 * ?rw ! k + (if k = 0 then 0 else t_carry (?rw ! (k - 1)))) mod 10" .
  qed
  have ng_ok: "guard_admits ?w' g_ng'"
    unfolding guard_admits_def
  proof (intro conjI allI impI)
    show "length g_ng' + 2 \<le> length ?w'"
      using adm_ng snd_ng w'_len unfolding guard_admits_def guard_ng_sound_def by simp
  next
    fix i assume hi: "i < length g_ng'"
    have hi0: "i < length g_ng" using hi snd_ng unfolding guard_ng_sound_def by simp
    have hi_w: "i + 2 < length w" using adm_ng hi0 unfolding guard_admits_def by simp
    let ?t = "word_triple ?rw i"
    have ht_in: "?t \<in> set (g_ng ! i)" using adm_ng hi0 unfolding guard_admits_def by simp
    have a0: "?rw ! i < 10" and a1: "?rw ! (i + 1) < 10" and a2: "?rw ! (i + 2) < 10"
      using dec_nth3[OF rdec] hi_w by simp_all
    note up = word_triple_unpack[OF a0 a1 a2]
    show "word_triple ?w' i \<in> set (g_ng' ! i)"
    proof (cases "i = 0")
      case True
      have wt: "word_triple ?w' 0 = ng_step 0 ?t"
        using w'_nth_body[of 0] w'_nth_body[of 1] w'_nth_body[of 2] hi_w ne True up
        unfolding word_triple_def ng_step_def by (simp add: numeral_2_eq_2)
      have ng0: "ng_step 0 ?t \<in> set (g_ng' ! 0)"
        using snd_ng[unfolded guard_ng_sound_def, THEN conjunct2, rule_format, OF hi0 ht_in] True
        by simp
      show ?thesis using True wt ng0 by simp
    next
      case False
      obtain k where ik: "i = Suc k" using False by (cases i) auto
      have hk0: "k < length g_ng" using hi0 ik by arith
      let ?p = "word_triple ?rw k"
      have hp_in: "?p \<in> set (g_ng ! k)" using adm_ng hk0 unfolding guard_admits_def by simp
      have ap0: "?rw ! k < 10" and ap1: "?rw ! (k + 1) < 10" and ap2: "?rw ! (k + 2) < 10"
        using dec_nth3[OF rdec] hi_w ik by simp_all
      note upp = word_triple_unpack[OF ap0 ap1 ap2]
      have ov: "?p mod 100 = ?t div 10"
        using upp(6) up(5) ik unfolding word_triple_def by (simp add: numeral_2_eq_2)
      have wt: "word_triple ?w' i = ng_step (t_carry (t_d0 ?p)) ?t"
        using w'_nth_body[of i] w'_nth_body[of "i + 1"] w'_nth_body[of "i + 2"]
          hi_w ik up upp(2)
        unfolding word_triple_def ng_step_def by (simp add: numeral_2_eq_2)
      have hp_lt: "?p < 1000" using upp(1) unfolding word_triple_def by simp
      have pin: "ng_step (t_carry (t_d0 ?p)) ?t \<in> set (g_ng' ! i)"
        using snd_ng[unfolded guard_ng_sound_def, THEN conjunct2, rule_format, OF hi0 ht_in]
          False ik hp_in hp_lt ov by simp
      show ?thesis using wt pin by simp
    qed
  qed
  have gr_ok: "guard_admits (rev ?w') g_gr'"
    unfolding guard_admits_def
  proof (intro conjI allI impI)
    show "length g_gr' + 2 \<le> length (rev ?w')"
      using adm_gr snd_gr w'_len unfolding guard_admits_def guard_gr_sound_def by simp
  next
    fix i assume hi: "i < length g_gr'"
    have hi0: "i < length g_gr" using hi snd_gr unfolding guard_gr_sound_def by simp
    have hi_w: "i + 2 < length w + birth"
      using adm_gr hi0 unfolding guard_admits_def by arith
    have rw'_nth: "\<And>m. m < length w \<Longrightarrow> rev ?w' ! (m + birth) =
        (2 * w ! m + (if m + 1 < length w then t_carry (w ! (m + 1)) else 0)) mod 10"
    proof -
      fix m assume hm: "m < length w"
      have idx: "length w - 1 - m < length w" using hm by arith
      have "rev ?w' ! (m + birth) = ?w' ! (length w - 1 - m)"
        using w'_len hm by (simp add: rev_nth)
      also have "... = (2 * ?rw ! (length w - 1 - m) +
          (if length w - 1 - m = 0 then 0 else t_carry (?rw ! (length w - 1 - m - 1)))) mod 10"
        by (rule w'_nth_body[OF idx])
      finally have rw_eq: "rev ?w' ! (m + birth) =
          (2 * ?rw ! (length w - 1 - m) +
            (if length w - 1 - m = 0 then 0 else t_carry (?rw ! (length w - 1 - m - 1)))) mod 10" .
      show "rev ?w' ! (m + birth) =
          (2 * w ! m + (if m + 1 < length w then t_carry (w ! (m + 1)) else 0)) mod 10"
      proof (cases "m + 1 < length w")
        case True
        have i1: "length w - 1 - m \<noteq> 0"
          and i2: "length w - 1 - m - 1 < length w"
          and i3: "length w - Suc (length w - 1 - m - 1) = m + 1" using True by linarith+
        show ?thesis using rw_eq True hm i1 i2 i3 by (simp add: rev_nth)
      next
        case False
        have meq: "length w - 1 = m" using hm False by linarith
        show ?thesis using rw_eq False hm ne meq by (simp add: rev_nth)
      qed
    qed
    show "word_triple (rev ?w') i \<in> set (g_gr' ! i)"
    proof (cases "birth = 1 \<and> i = 0")
      case True
      have top: "rev ?w' ! 0 = 1" using w'_eq True blen by simp
      have up0: "word_triple w 0 = t_pack (w ! 0) (w ! 1) (w ! 2)"
        unfolding word_triple_def by (simp add: numeral_2_eq_2)
      have wt: "word_triple (rev ?w') 0 = gr_birth (word_triple w 0)"
        using top rw'_nth[of 0] rw'_nth[of 1] w_ge3 ne True
          word_triple_unpack[OF d0_lt d1_lt d2_lt] up0
        unfolding word_triple_def gr_birth_def by (simp add: numeral_2_eq_2)
      have gin: "gr_birth (word_triple w 0) \<in> set (g_gr' ! 0)"
        using snd_gr True t0_in unfolding guard_gr_sound_def by simp
      show ?thesis using True wt gin by simp
    next
      case False
      have ib: "birth \<le> i" using False snd_gr unfolding guard_gr_sound_def by auto
      obtain j where ij: "i = j + birth" using ib by (metis le_Suc_ex add.commute)
      have hj0: "j < length g_gr - birth" using hi0 ij by arith
      have hj_w: "j + 2 < length w" using adm_gr hj0 unfolding guard_admits_def by arith
      let ?t = "word_triple w j"
      have ht_in: "?t \<in> set (g_gr ! j)" using adm_gr hj0 unfolding guard_admits_def by simp
      have a0: "w ! j < 10" and a1: "w ! (j + 1) < 10" and a2: "w ! (j + 2) < 10"
        using dec_nth3[OF dec] hj_w by simp_all
      note up = word_triple_unpack[OF a0 a1 a2]
      let ?c = "if j + 3 < length w then t_carry (w ! (j + 3)) else 0"
      have wt: "word_triple (rev ?w') (j + birth) = gr_step ?t ?c"
        using rw'_nth[of j] rw'_nth[of "j + 1"] rw'_nth[of "j + 2"] hj_w up
        unfolding word_triple_def gr_step_def by (simp add: numeral_2_eq_2 numeral_3_eq_3)
      show ?thesis
      proof (cases "Suc j < length g_gr")
        case True
        have hj3: "j + 3 < length w" using adm_gr True unfolding guard_admits_def by arith
        let ?q = "word_triple w (Suc j)"
        have hq_in: "?q \<in> set (g_gr ! Suc j)" using adm_gr True unfolding guard_admits_def by simp
        have aq0: "w ! Suc j < 10" and aq1: "w ! (Suc j + 1) < 10" and aq2: "w ! (Suc j + 2) < 10"
          using dec_nth3[OF dec] hj3 by simp_all
        note upq = word_triple_unpack[OF aq0 aq1 aq2]
        have ov: "?q div 10 = ?t mod 100"
          using upq(5) up(6) unfolding word_triple_def by (simp add: numeral_2_eq_2)
        have ceq: "?c = t_carry (t_d2 ?q)" using hj3 upq(4) unfolding word_triple_def by (simp add: numeral_2_eq_2 numeral_3_eq_3)
        have hq_lt: "?q < 1000" using upq(1) unfolding word_triple_def by simp
        have gin: "gr_step ?t (t_carry (t_d2 ?q)) \<in> set (g_gr' ! (j + birth))"
          using snd_gr[unfolded guard_gr_sound_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
              THEN conjunct2, THEN conjunct2, rule_format, OF hj0 ht_in]
            True hq_in hq_lt ov by simp
        show ?thesis using ij wt ceq gin by simp
      next
        case False
        have c01: "?c = 0 \<or> ?c = 1" unfolding t_carry_def by simp
        have gin: "gr_step ?t 0 \<in> set (g_gr' ! (j + birth)) \<and>
            gr_step ?t 1 \<in> set (g_gr' ! (j + birth))"
          using snd_gr[unfolded guard_gr_sound_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
              THEN conjunct2, THEN conjunct2, rule_format, OF hj0 ht_in]
            False by simp
        show ?thesis using ij wt c01 gin by auto
      qed
    qed
  qed
  show ?thesis using w'_dec w'_ne w'_last w'_len ng_ok gr_ok by blast
qed

lemma guard_admits_mono:
  assumes "guard_admits xs g1" "guard_subset g1 g2"
  shows "guard_admits xs g2"
  using assms unfolding guard_admits_def guard_subset_def subset_eq by simp

definition rail_digit :: "bool \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "rail_digit complementary cut w t =
    (if (even t) = complementary then (rev w) ! (cut - 1) else w ! (cut - 1))"

lemma even_mod_even:
  fixes p k :: nat
  assumes "even p"
  shows "even (k mod p) = even k"
proof -
  have m: "even (k div p * p)" using assms by simp
  show ?thesis using div_mult_mod_eq[of k p] m by (metis even_add)
qed

lemma guard_cycle_sound:
  fixes w0 :: "nat list" and period cut :: nat and complementary :: bool
    and near far :: "nat \<Rightarrow> nat list list"
    and births reads :: "nat \<Rightarrow> nat"
  assumes p_pos: "0 < period" and p_even: "even period"
    and cut_pos: "0 < cut"
    and dec0: "reflected_decimal w0" and ne0: "w0 \<noteq> []"
    and start_near: "guard_admits (if complementary then rev w0 else w0) (near 0)"
    and start_far: "guard_admits (if complementary then w0 else rev w0) (far 0)"
    and step_near: "\<And>b. b < period \<Longrightarrow>
      if (even b) = complementary then guard_ng_sound (near b) (near (Suc b))
      else guard_gr_sound (births b) (near b) (near (Suc b))"
    and step_far: "\<And>b. b < period \<Longrightarrow>
      if (even b) = complementary then guard_gr_sound (births b) (far b) (far (Suc b))
      else guard_ng_sound (far b) (far (Suc b))"
    and close_near: "guard_subset (near period) (near 0)"
    and close_far: "guard_subset (far period) (far 0)"
    and read_ok: "\<And>b. b < period \<Longrightarrow> guard_reads_digit (near b) (cut - 1) (reads b)"
  shows "let wt = (reflected_physical_word 2 ^^ k) w0; b = k mod period in
    reflected_decimal wt \<and> wt \<noteq> [] \<and>
    length wt = length w0 + (\<Sum>j < k. births (j mod period)) \<and>
    guard_admits (if (even b) = complementary then rev wt else wt) (near b) \<and>
    guard_admits (if (even b) = complementary then wt else rev wt) (far b) \<and>
    rail_digit complementary cut wt k = reads b"
proof (induction k)
  case 0
  have r0: "guard_reads_digit (near 0) (cut - 1) (reads 0)" using read_ok p_pos by simp
  have "rail_digit complementary cut w0 0 = reads 0"
  proof -
    let ?s = "if complementary then rev w0 else w0"
    have len: "cut - 1 + 2 < length ?s"
      using start_near r0 unfolding guard_admits_def guard_reads_digit_def by arith
    have sdec: "reflected_decimal ?s" using dec0 by (cases complementary) (simp_all add: list_all_iff)
    have a0: "?s ! (cut - 1) < 10" and a1: "?s ! (cut - 1 + 1) < 10"
      and a2: "?s ! (cut - 1 + 2) < 10"
      using dec_nth3[OF sdec len] by simp_all
    have in0: "word_triple ?s (cut - 1) \<in> set (near 0 ! (cut - 1))"
      using start_near r0 unfolding guard_admits_def guard_reads_digit_def by simp
    show ?thesis using r0 in0 word_triple_unpack(2)[OF a0 a1 a2]
      unfolding guard_reads_digit_def word_triple_def rail_digit_def by simp
  qed
  then show ?case using dec0 ne0 start_near start_far by (simp add: Let_def)
next
  case (Suc k)
  let ?wt = "(reflected_physical_word 2 ^^ k) w0"
  let ?wt' = "reflected_physical_word 2 ?wt"
  let ?b = "k mod period"
  have ih: "reflected_decimal ?wt" "?wt \<noteq> []"
    "length ?wt = length w0 + (\<Sum>j < k. births (j mod period))"
    "guard_admits (if (even ?b) = complementary then rev ?wt else ?wt) (near ?b)"
    "guard_admits (if (even ?b) = complementary then ?wt else rev ?wt) (far ?b)"
    using Suc.IH by (simp_all add: Let_def)
  have hb: "?b < period" using p_pos by simp
  have step_res: "reflected_decimal ?wt' \<and> ?wt' \<noteq> [] \<and>
      length ?wt' = length ?wt + births ?b \<and>
      guard_admits (if (even (Suc ?b)) = complementary then rev ?wt' else ?wt') (near (Suc ?b)) \<and>
      guard_admits (if (even (Suc ?b)) = complementary then ?wt' else rev ?wt') (far (Suc ?b))"
  proof (cases "(even ?b) = complementary")
    case True
    note s = guard_two_sided_step[OF ih(1,2),
      of "near ?b" "far ?b" "near (Suc ?b)" "births ?b" "far (Suc ?b)"]
    show ?thesis using s ih(4,5) step_near[OF hb] step_far[OF hb] True by simp
  next
    case False
    note s = guard_two_sided_step[OF ih(1,2),
      of "far ?b" "near ?b" "far (Suc ?b)" "births ?b" "near (Suc ?b)"]
    show ?thesis using s ih(4,5) step_near[OF hb] step_far[OF hb] False by simp
  qed
  let ?b' = "Suc k mod period"
  have par_eq: "even ?b' = even (Suc ?b)"
    using p_even even_mod_even[OF p_even, of "Suc k"] even_mod_even[OF p_even, of k] by simp
  have adm': "guard_admits (if (even ?b') = complementary then rev ?wt' else ?wt') (near ?b') \<and>
      guard_admits (if (even ?b') = complementary then ?wt' else rev ?wt') (far ?b')"
  proof (cases "Suc ?b = period")
    case True
    have b'0: "?b' = 0" using True by (simp add: mod_Suc)
    show ?thesis using step_res True b'0 par_eq
      guard_admits_mono[OF _ close_near] guard_admits_mono[OF _ close_far] by simp
  next
    case False
    have b'eq: "?b' = Suc ?b" using False hb by (simp add: mod_Suc)
    show ?thesis using step_res b'eq by simp
  qed
  have par_k: "even (Suc k) = even ?b'"
    using even_mod_even[OF p_even, of "Suc k"] by simp
  have rd: "rail_digit complementary cut ?wt' (Suc k) = reads ?b'"
  proof -
    let ?s = "if (even ?b') = complementary then rev ?wt' else ?wt'"
    have r: "guard_reads_digit (near ?b') (cut - 1) (reads ?b')"
      using read_ok p_pos by simp
    have len: "cut - 1 + 2 < length ?s"
      using adm' r unfolding guard_admits_def guard_reads_digit_def by arith
    have sdec: "reflected_decimal ?s"
      using step_res by (cases "(even ?b') = complementary") (simp_all add: list_all_iff)
    have a0: "?s ! (cut - 1) < 10" and a1: "?s ! (cut - 1 + 1) < 10"
      and a2: "?s ! (cut - 1 + 2) < 10"
      using dec_nth3[OF sdec len] by simp_all
    have in_b: "word_triple ?s (cut - 1) \<in> set (near ?b' ! (cut - 1))"
      using adm' r unfolding guard_admits_def guard_reads_digit_def by simp
    show ?thesis using r in_b word_triple_unpack(2)[OF a0 a1 a2] par_k
      unfolding guard_reads_digit_def word_triple_def rail_digit_def by simp
  qed
  show ?case using step_res ih(3) adm' rd
    by (simp add: Let_def)
qed

ML \<open>
  val checked = @{thms decode_b3_decimal decode_b3_list_decimal decode_b3_list_append
    decimal_lsd_value_decode_b3 decode_b3_rev_block decimal_block_run_step3
    m_rev3_exact e_rev3_pad_equiv m_rev3_pad_step e_rev3_pad_step
    decode_b3_drop_zero_head reflected_pad_equiv_strip reflected_strip_canonical
    decimal_block_run_nth decimal_block_run_snd word_triple_unpack
    guard_two_sided_step guard_admits_mono guard_cycle_sound};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then ()
    else error "Double_Reverse_Overlap_Guard depends on an oracle or skipped proof";
\<close>

end
