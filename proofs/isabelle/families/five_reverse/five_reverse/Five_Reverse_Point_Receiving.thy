theory Five_Reverse_Point_Receiving
  imports Five_Reverse_Bounds Five_Reverse_Wave_Readout
begin

declare decimal_reverse.simps[simp del] decimal_digit_count.simps[simp del]

definition five_point_digit :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_point_digit n i = n div 10^i mod 10"

lemma five_point_word_digit:
  assumes "reflected_decimal word"
  shows "five_point_digit (decimal_lsd_value word) i = reflected_padded_source word i"
  using assms
proof (induction i arbitrary: word)
  case 0
  then show ?case by (cases word)
    (simp_all add: five_point_digit_def reflected_padded_source_def decimal_word_split add.commute)
next
  case (Suc i)
  then show ?case by (cases word)
    (simp_all add: five_point_digit_def reflected_padded_source_cons
      reflected_padded_source_def decimal_word_split div_mult2_eq power_Suc mult.commute add.commute)
qed

lemma five_point_padded_trim:
  "reflected_padded_source (reflected_trim_high word) i = reflected_padded_source word i"
proof (induction word rule: rev_induct)
  case Nil
  then show ?case by (simp add: reflected_trim_high_def)
next
  case (snoc digit rest)
  show ?case
  proof (cases "digit=0")
    case True
    then show ?thesis using snoc.IH
      by (auto simp: reflected_trim_high_def reflected_padded_source_def nth_append)
  next
    case False
    then show ?thesis by (simp add: reflected_trim_high_def)
  qed
qed

lemma five_point_padded_drop:
  "reflected_padded_source (drop t word) j = reflected_padded_source word (t+j)"
proof -
  have "j < length word - t \<longleftrightarrow> t+j < length word" by arith
  then show ?thesis by (simp add: reflected_padded_source_def nth_drop)
qed

lemma five_point_physical_decimal:
  assumes "reflected_decimal word"
  shows "reflected_decimal (reflected_physical_word 5 word)"
  using reflected_padded_multiply_decimal[where multiplier=5 and source="rev word"] assms
  by (auto simp: reflected_physical_word_def reflected_trim_high_def list_all_iff
    dest: set_dropWhileD)

definition five_point_two_word :: "nat list \<Rightarrow> nat list" where
  "five_point_two_word word = reflected_physical_word 5 (reflected_physical_word 5 word)"

definition five_point_border :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "five_point_border a b = (a=5 \<or> a=0 \<and> b\<noteq>0 \<and> b\<noteq>5)"

definition five_point_trim :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_point_trim a b = (if a\<noteq>0 then 0 else if b=1 then 2 else 1)"

lemma five_point_E_at:
  "reflected_decimal word \<Longrightarrow>
    reflected_padded_source (reflected_padded_E 5 word) i =
    reflected_E_digit 5 (reflected_padded_source word) i"
  by (rule reflected_padded_E_source_digit) simp_all

lemma five_point_E_trim:
  assumes dec: "reflected_decimal word"
    and border: "five_point_border (reflected_padded_source word 0) (reflected_padded_source word 1)"
  shows "reflected_trim_low (reflected_padded_E 5 word) =
    drop (five_point_trim (reflected_padded_source word 0) (reflected_padded_source word 1))
      (reflected_padded_E 5 word)"
proof -
  let ?w = "reflected_padded_E 5 word"
  let ?s = "reflected_padded_source word"
  have len: "length ?w = Suc (length word)"
    by (simp add: reflected_padded_E_def reflected_padded_multiply_length)
  have e: "reflected_padded_source ?w 0 = ?s 0 div 2"
    "reflected_padded_source ?w 1 = ?s 1 div 2 + 5*(?s 0 mod 2)"
    "reflected_padded_source ?w 2 = ?s 2 div 2 + 5*(?s 1 mod 2)"
    by (simp_all add: five_point_E_at[OF dec] reflected_E_digit_def reflected_previous_def)
  have "0 < length word" using border by (cases word)
    (auto simp: five_point_border_def reflected_padded_source_def)
  then have enough: "2 \<le> length ?w" using len by arith
  obtain x xs where w: "?w=x#xs" using enough by (cases ?w) auto
  then obtain y ys where xs: "xs=y#ys" using enough by (cases xs) auto
  have start: "x=?s 0 div 2" "y=?s 1 div 2 + 5*(?s 0 mod 2)"
    using e w xs by (simp_all add: reflected_padded_source_def)
  show ?thesis
  proof (cases "?s 0=5")
    case True
    then show ?thesis using w xs start by (simp add: reflected_trim_low_def five_point_trim_def)
  next
    case False
    have a: "?s 0=0" and b: "?s 1\<noteq>0" using border False by (auto simp: five_point_border_def)
    show ?thesis
    proof (cases "?s 1=1")
      case True
      have pos: "reflected_padded_source ?w 2 > 0" using True e(3) by simp
      then obtain z zs where ys: "ys=z#zs" using w xs
        by (cases ys) (auto simp: reflected_padded_source_def)
      have "z>0" using pos w xs ys by (simp add: reflected_padded_source_def)
      then show ?thesis using True a start w xs ys
        by (simp add: reflected_trim_low_def five_point_trim_def)
    next
      case False
      have "?s 1 div 2 > 0" using b False by presburger
      then show ?thesis using False a start w xs
        by (simp add: reflected_trim_low_def five_point_trim_def)
    qed
  qed
qed

definition five_point_stencil :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_point_stencil a b c =
    5*((5*(b mod 2)+c div 2) mod 2) + (5*(a mod 2)+b div 2) div 2"

definition five_stage_digit :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_stage_digit a b = 5 * (a mod 2) + b div 2"

lemma five_point_stencil_stage_join:
  "five_point_stencil a b c =
    5 * (five_stage_digit b c mod 2) + five_stage_digit a b div 2"
  by (simp add: five_point_stencil_def five_stage_digit_def)

lemma five_stage_equal_digit_different_seam:
  "five_stage_digit 4 9 = five_stage_digit 2 9 \<and> (4::nat) \<noteq> 2"
  by (simp add: five_stage_digit_def)

lemma five_point_two_projection:
  assumes dec: "reflected_decimal word"
    and border: "five_point_border (reflected_padded_source word 0) (reflected_padded_source word 1)"
    and trim: "t=five_point_trim (reflected_padded_source word 0) (reflected_padded_source word 1)"
  shows "reflected_padded_source (five_point_two_word word) j =
    reflected_M_digit 5 (\<lambda>i. reflected_E_digit 5 (reflected_padded_source word) (t+i)) j"
proof -
  let ?e = "reflected_padded_E 5 word"
  have reduced: "reflected_padded_source (five_point_two_word word) j =
      reflected_padded_source (reflected_padded_multiply 5 (drop t ?e)) j"
    using five_point_E_trim[OF dec border] trim
    by (simp only: five_point_two_word_def reflected_physical_two_step_padded
      five_point_padded_trim reflected_trim_low_def[symmetric])
  have e_decimal: "reflected_decimal ?e" by (rule reflected_padded_E_decimal[OF _ dec]) simp
  have d_decimal: "reflected_decimal (drop t ?e)"
    using e_decimal by (auto simp: list_all_iff in_set_dropD)
  have m: "(5::nat)=2 \<or> 5=5" by simp
  have input: "reflected_padded_source (drop t ?e) =
      (\<lambda>i. reflected_E_digit 5 (reflected_padded_source word) (t+i))"
    by (rule ext) (simp only: five_point_padded_drop five_point_E_at[OF dec])
  show ?thesis by (simp only: reduced reflected_padded_multiply_M_source[OF m d_decimal] input)
qed

lemma five_point_two_interior:
  assumes dec: "reflected_decimal word"
    and border: "five_point_border (reflected_padded_source word 0) (reflected_padded_source word 1)"
    and positive: "j>0" and inside: "j+t\<ge>2"
    and trim: "t=five_point_trim (reflected_padded_source word 0) (reflected_padded_source word 1)"
  shows "reflected_padded_source (five_point_two_word word) j =
    five_point_stencil (reflected_padded_source word (j+t-2))
      (reflected_padded_source word (j+t-1)) (reflected_padded_source word (j+t))"
proof -
  have earlier: "t+(j-1)=j+t-1" "t+(j-1)-1=j+t-2" using positive inside by arith+
  show ?thesis
    using positive inside earlier
    by (simp add: five_point_two_projection[OF dec border trim] reflected_M_digit_def
      reflected_E_digit_def reflected_previous_def five_point_stencil_def add.commute numeral_2_eq_2)
qed

theorem five_point_two_stages_physical:
  assumes dec: "reflected_decimal word"
    and border: "five_point_border (reflected_padded_source word 0) (reflected_padded_source word 1)"
    and positive: "j>0" and inside: "j+t\<ge>2"
    and trim: "t=five_point_trim (reflected_padded_source word 0) (reflected_padded_source word 1)"
  shows "reflected_padded_source (five_point_two_word word) j =
    5 * (five_stage_digit (reflected_padded_source word (j+t-1))
      (reflected_padded_source word (j+t)) mod 2) +
    five_stage_digit (reflected_padded_source word (j+t-2))
      (reflected_padded_source word (j+t-1)) div 2"
  using five_point_two_interior[OF dec border positive inside trim]
  by (simp add: five_point_stencil_stage_join)

lemma five_point_has_canonical_word:
  assumes "n>0"
  obtains word where "reflected_decimal word" "word\<noteq>[]" "last word>0"
    "decimal_lsd_value word=n"
proof -
  have "\<exists>word. reflected_decimal word \<and> word\<noteq>[] \<and> last word>0 \<and>
     decimal_lsd_value word=n" if "n>0"
    using that
  proof (induction n rule: less_induct)
    case (less n)
    show ?case
    proof (cases "n<10")
      case True
      show ?thesis using True less.prems by (intro exI[of _ "[n]"]) simp
    next
      case False
      then have "n div 10 < n" "n div 10>0" by simp_all
      then obtain rest where tail: "reflected_decimal rest" "rest\<noteq>[]" "last rest>0"
        "decimal_lsd_value rest=n div 10" using less.IH by blast
      have val: "decimal_lsd_value (n mod 10 # rest)=n"
        using tail(4) div_mult_mod_eq[of n 10] by (simp add: algebra_simps)
      show ?thesis using tail val by (intro exI[of _ "n mod 10 # rest"]) simp
    qed
  qed
  then show thesis using assms that by blast
qed

lemma five_point_reverse_unit:
  assumes "n>0"
  shows "decimal_reverse n>0" "decimal_reverse n mod 10\<noteq>0"
proof -
  obtain w where d: "reflected_decimal w" "w\<noteq>[]" "last w>0"
    and n: "decimal_lsd_value w=n" using five_point_has_canonical_word[OF assms] by blast
  have rev: "decimal_reverse n = decimal_lsd_value (rev w)"
    using decimal_reverse_lsd_value[OF d] n by simp
  have nonempty: "rev w\<noteq>[]" using d(2) by simp
  have cell: "reflected_padded_source (rev w) 0 = last w"
  proof -
    have "(rev w) ! 0 = hd (rev w)" by (rule hd_conv_nth[symmetric, OF nonempty])
    also have "\<dots> = last w" using d(2) by (simp add: hd_rev)
    finally show ?thesis using nonempty by (simp add: reflected_padded_source_def)
  qed
  have low: "five_point_digit (decimal_reverse n) 0 = last w"
    unfolding rev using five_point_word_digit[of "rev w" 0] d cell by simp
  show "decimal_reverse n>0" "decimal_reverse n mod 10\<noteq>0"
    using low d(3) unfolding five_point_digit_def by auto
qed

lemma five_point_reverse_twice:
  assumes "n>0" "n mod 10\<noteq>0"
  shows "decimal_reverse (decimal_reverse n)=n"
proof -
  obtain w where d: "reflected_decimal w" "w\<noteq>[]" "last w>0"
    and n: "decimal_lsd_value w=n" using five_point_has_canonical_word[OF assms(1)] by blast
  have head_eq: "hd w=w!0" by (rule hd_conv_nth[OF d(2)])
  have head: "hd w>0"
    using five_point_word_digit[OF d(1), of 0] assms(2) d(2) n
    by (simp add: five_point_digit_def reflected_padded_source_def head_eq)
  have rev: "decimal_reverse n=decimal_lsd_value (rev w)"
    using decimal_reverse_lsd_value[OF d] n by simp
  have restored: "decimal_reverse (decimal_lsd_value (rev w))=decimal_lsd_value (rev (rev w))"
    by (rule decimal_reverse_lsd_value) (use d head in \<open>simp_all add: last_rev\<close>)
  show ?thesis by (simp only: rev restored rev_rev_ident n)
qed

definition five_point_image :: "nat \<Rightarrow> bool" where
  "five_point_image n = (n>0 \<and> n mod 5=0 \<and> n div 5 mod 10\<noteq>0)"

theorem five_point_image_exact:
  "five_point_image n \<longleftrightarrow> (\<exists>p>0. five_reverse_step p=n)"
proof
  assume image: "five_point_image n"
  have pos: "n div 5>0" and unit: "n div 5 mod 10\<noteq>0"
    using image unfolding five_point_image_def by presburger+
  have scale: "5*(n div 5)=n" using image unfolding five_point_image_def by presburger
  show "\<exists>p>0. five_reverse_step p=n"
    using five_point_reverse_unit(1)[OF pos] five_point_reverse_twice[OF pos unit] scale
    by (intro exI[of _ "decimal_reverse (n div 5)"]) (simp add: five_reverse_step_def)
next
  assume "\<exists>p>0. five_reverse_step p=n"
  then obtain p where "p>0" "n=5*decimal_reverse p" by (auto simp: five_reverse_step_def)
  then show "five_point_image n" using five_point_reverse_unit[of p]
    by (simp add: five_point_image_def)
qed

lemma five_point_image_low_border:
  "five_point_image n = (n mod 1000 mod 5=0 \<and> n mod 1000 mod 50\<noteq>0)"
proof -
  have d: "(5::nat) dvd 1000" "(50::nat) dvd 1000" by simp_all
  have fifty: "n mod 50 = 5*(n div 5 mod 10)+n mod 5"
    using mod_mult2_eq[of n 5 10] by simp
  show ?thesis unfolding five_point_image_def mod_mod_cancel[OF d(1)] mod_mod_cancel[OF d(2)]
    using fifty by (cases n) auto
qed

lemma five_point_image_border:
  assumes "five_point_image n"
  shows "five_point_border (five_point_digit n 0) (five_point_digit n 1)"
proof -
  let ?a = "n mod 10"
  let ?b = "n div 10 mod 10"
  have five: "n mod 5=0" and quotient: "n div 5 mod 10\<noteq>0"
    using assms unfolding five_point_image_def by auto
  have low: "?a=5*(n div 5 mod 2)" using mod_mult2_eq[of n 5 2] five by simp
  have parity: "n div 5 mod 2<2" by simp
  have split: "(r::nat)<2 \<Longrightarrow> r=0 \<or> r=1" for r by arith
  have cases: "?a=0 \<or> ?a=5" using low split[OF parity] by auto
  have r1: "n mod 50 = 5*(n div 5 mod 10)" using mod_mult2_eq[of n 5 10] five by simp
  have d: "(5::nat) dvd 10" by simp
  have r2: "n mod 50 = 10*(?b mod 5)+?a"
    using mod_mult2_eq[of n 10 5] by (simp add: mod_mod_cancel[OF d])
  have "five_point_border ?a ?b"
    using cases r1 r2 quotient by (auto simp: five_point_border_def)
  then show ?thesis by (simp add: five_point_digit_def)
qed

lemma five_point_two_value:
  assumes dec: "reflected_decimal word" and canonical: "reflected_trim_high word=word"
  shows "decimal_lsd_value (five_point_two_word word) =
    five_reverse_orbit 2 (decimal_lsd_value word)"
proof -
  have eq: "(reflected_physical_word 5 ^^ 2) word = five_point_two_word word"
    by (simp add: five_point_two_word_def numeral_eq_Suc)
  have m: "(5::nat)=2 \<or> 5=5" by simp
  show ?thesis
    using reflected_physical_clock_value[OF m dec canonical, of 2]
    by (simp only: eq five_reverse_funpow_orbit)
qed

lemma five_point_two_canonical:
  "reflected_trim_high (five_point_two_word word) = five_point_two_word word"
  by (simp add: five_point_two_word_def reflected_physical_word_def reflected_trim_high_def)

lemma five_point_two_decimal:
  "reflected_decimal word \<Longrightarrow> reflected_decimal (five_point_two_word word)"
  unfolding five_point_two_word_def by (intro five_point_physical_decimal)

lemma five_point_two_image:
  assumes "reflected_decimal word" "reflected_trim_high word=word"
    "five_point_image (decimal_lsd_value word)"
  shows "five_point_image (decimal_lsd_value (five_point_two_word word))"
proof -
  have n: "0<decimal_lsd_value word" using assms(3) by (simp add: five_point_image_def)
  have first: "0<five_reverse_step (decimal_lsd_value word)"
    using five_point_reverse_unit(1)[OF n] by (simp add: five_reverse_step_def)
  obtain z where "z=five_reverse_step (decimal_lsd_value word)" by simp
  then have "z>0" "five_reverse_step z = decimal_lsd_value (five_point_two_word word)"
    using first five_point_two_value[OF assms(1,2)]
    by (simp_all add: numeral_eq_Suc)
  then show ?thesis unfolding five_point_image_exact by blast
qed

definition five_point_align :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "five_point_align a b c =
    (if a=5 then 1-int (b div 2 mod 2)
     else if b=1 then -int (c div 2 mod 2)
     else if b=4 then int (c div 2 mod 2)-1
     else if b\<in>{2,3,6,7} then 1 else 0)"

lemma five_point_alignment_bounds:
  "-1 \<le> five_point_align a b c" "five_point_align a b c \<le> 1"
  unfolding five_point_align_def by (auto split: if_splits; presburger)+

lemma five_point_width_arithmetic:
  fixes a b c d :: nat
  assumes a: "five_point_border a b" and b: "b<10" and c: "c<10"
  defines "t \<equiv> five_point_trim a b"
    and "u \<equiv> (if a=5 then 2 else if b=1 then 5+c div 2 else b div 2)"
    and "v \<equiv> (if a=5 then 5+b div 2
             else if b=1 then 5*(c mod 2)+d div 2 else 5*(b mod 2)+c div 2)"
  shows "2-int t-int (five_point_trim (5*(u mod 2)) (5*(v mod 2)+u div 2))
     = five_point_align a b c"
proof (cases "a=5")
  case True
  have bcases: "b=0 \<or> b=1 \<or> b=2 \<or> b=3 \<or> b=4 \<or>
    b=5 \<or> b=6 \<or> b=7 \<or> b=8 \<or> b=9" using b by arith
  show ?thesis using True bcases unfolding t_def u_def v_def five_point_trim_def five_point_align_def
    by (elim disjE; simp)
next
  case False
  have a0: "a=0" and bc:
      "b=1 \<or> b=2 \<or> b=3 \<or> b=4 \<or> b=6 \<or> b=7 \<or> b=8 \<or> b=9"
     using a b False unfolding five_point_border_def by (auto; arith)+
  have cc: "c=0 \<or> c=1 \<or> c=2 \<or> c=3 \<or> c=4 \<or>
    c=5 \<or> c=6 \<or> c=7 \<or> c=8 \<or> c=9" using c by arith
  have large: "five_point_trim (5*(x mod 2)) (5*(y mod 2)+x div 2) =
      (if x mod 2=0 then 1 else 0)" if "x\<ge>5" for x y
  proof -
    have divide: "x div 2\<ge>2" using that by presburger
    have different: "5*(y mod 2)+x div 2\<noteq>1" using divide by arith
    show ?thesis using different by (auto simp: five_point_trim_def)
  qed
  have skip: "five_point_trim (5*((5+c div 2) mod 2)) (5*(y mod 2)+(5+c div 2) div 2) =
     (if (5+c div 2) mod 2=0 then 1 else 0)" for y
    by (rule large) simp
  show ?thesis
    using a0 bc cc unfolding t_def u_def v_def five_point_align_def
    by (elim disjE; simp add: skip five_point_trim_def)
qed

theorem five_point_width_transport:
  assumes dec: "reflected_decimal word"
    and border: "five_point_border (reflected_padded_source word 0) (reflected_padded_source word 1)"
  defines "s \<equiv> reflected_padded_source word"
    and "next \<equiv> reflected_padded_source (five_point_two_word word)"
  shows "2-int (five_point_trim (s 0) (s 1))-int (five_point_trim (next 0) (next 1))
    = five_point_align (s 0) (s 1) (s 2)"
proof -
  let ?t = "five_point_trim (s 0) (s 1)"
  let ?u = "if s 0=5 then 2 else if s 1=1 then 5+s 2 div 2 else s 1 div 2"
  let ?v = "if s 0=5 then 5+s 1 div 2
      else if s 1=1 then 5*(s 2 mod 2)+s 3 div 2 else 5*(s 1 mod 2)+s 2 div 2"
  have b: "five_point_border (s 0) (s 1)" using border by (simp only: s_def)
  have choice: "s 0=5 \<or> s 0=0" using b by (auto simp: five_point_border_def)
  have two: "Suc (Suc 0) = (2::nat)" by (rule numeral_2_eq_2[symmetric])
  have arithmetic: "(5::nat) div Suc (Suc 0) = Suc (Suc 0)"
    "(5::nat) mod Suc (Suc 0) = Suc 0" "Suc (Suc (Suc 0)) = 3"
    by (simp only: two; simp)+
  have u: "reflected_E_digit 5 s (?t+0) = ?u" and
    v: "reflected_E_digit 5 s (?t+1) = ?v"
    using choice
    by (auto simp: five_point_trim_def reflected_E_digit_def reflected_previous_def numeral_2_eq_2 add.commute arithmetic)
  have projection: "next j = reflected_M_digit 5 (\<lambda>i. reflected_E_digit 5 s (?t+i)) j" for j
    unfolding next_def s_def by (rule five_point_two_projection[OF dec border refl])
  have zeroth: "reflected_E_digit 5 s ?t=?u" using u by simp
  have raw: "next 0=5*(reflected_E_digit 5 s ?t mod 2)"
    "next 1=5*(reflected_E_digit 5 s (?t+1) mod 2) + reflected_E_digit 5 s ?t div 2"
    by (simp_all add: projection reflected_M_digit_def reflected_previous_def numeral_2_eq_2)
  have low: "next 0=5*(?u mod 2)" "next 1=5*(?v mod 2)+?u div 2"
    by (simp_all only: raw zeroth v)
  have cell: "s j<10" for j
    using five_point_word_digit[OF dec, of j] unfolding five_point_digit_def s_def by simp
  show ?thesis unfolding low
    by (rule five_point_width_arithmetic[OF b cell cell])
qed
definition five_point_gate :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "five_point_gate s d =
    (let n=5*(s mod 2)+d div 2 in (d mod 2 + 2*(n div 2),5*(n mod 2)+s div 2))"

lemma five_point_gate_bounds:
  assumes "s<10" "d<10"
  shows "fst (five_point_gate s d)<10" "snd (five_point_gate s d)<10"
proof -
  let ?n = "5*(s mod 2)+d div 2"
  have carry: "s div 2<5" and digit: "d div 2<5"
    using assms by (simp_all add: div_less_iff_less_mult)
  have "s mod 2<2" by simp
  with digit have "?n<10" by arith
  then have "?n div 2<5" by (simp add: div_less_iff_less_mult)
  moreover have "d mod 2<2" "?n mod 2<2" by simp_all
  ultimately show "fst (five_point_gate s d)<10" "snd (five_point_gate s d)<10"
    using carry unfolding five_point_gate_def Let_def by (simp; arith)+
qed

lemma five_point_gate_ports:
  "fst (five_point_gate s d) mod 2 = d mod 2"
  "fst (five_point_gate s d) div 2 = (5*(s mod 2)+d div 2) div 2"
  "snd (five_point_gate s d) = 5*((5*(s mod 2)+d div 2) mod 2)+s div 2"
  by (simp_all add: five_point_gate_def Let_def mult.commute add.commute)

lemma five_point_gate_local:
  "snd (five_point_gate (fst (five_point_gate (fst (five_point_gate s a)) b)) c) =
     five_point_stencil a b c"
  by (simp only: five_point_gate_ports five_point_stencil_def)

definition five_point_chain :: "(nat \<times> nat) \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<times> nat" where
  "five_point_chain s d =
    (let lo=five_point_gate (fst s) d; hi=five_point_gate (snd s) (snd lo)
     in ((fst lo,fst hi),snd hi))"

definition five_point_seam :: "nat list \<Rightarrow> nat \<times> nat" where
  "five_point_seam cells = foldl (\<lambda>s d. fst (five_point_chain s d)) (0,0) cells"

lemma five_point_chain_base:
  "snd (five_point_chain s d) = snd (five_point_chain s (2*(d div 2)))"
  by (simp add: five_point_chain_def five_point_gate_ports(3) Let_def)

lemma five_point_chain_bounds:
  assumes "fst s<10" "snd s<10" "d<10"
  shows "fst (fst (five_point_chain s d))<10" "snd (fst (five_point_chain s d))<10"
  using five_point_gate_bounds[OF assms(1,3)]
    five_point_gate_bounds[OF assms(2) five_point_gate_bounds(2)[OF assms(1,3)]]
  by (simp_all add: five_point_chain_def Let_def)

lemma five_point_fold_bounds:
  assumes "reflected_decimal cells" "fst s<10" "snd s<10"
  shows "fst (foldl (\<lambda>s d. fst (five_point_chain s d)) s cells)<10 \<and>
    snd (foldl (\<lambda>s d. fst (five_point_chain s d)) s cells)<10"
  using assms
proof (induction cells arbitrary: s)
  case Nil
  then show ?case by simp
next
  case (Cons d cells)
  have rest: "reflected_decimal cells" and digit: "d<10" using Cons.prems(1) by simp_all
  show ?case using Cons.IH[OF rest five_point_chain_bounds[OF Cons.prems(2,3) digit]] by simp
qed

lemma five_point_chain_local:
  "snd (five_point_chain (five_point_seam [a,b,c,d]) e) =
    five_point_stencil (five_point_stencil a b c)
      (five_point_stencil b c d) (five_point_stencil c d e)"
proof -
  let ?h = "snd (five_point_seam [a,b])"
  let ?a = "five_point_stencil a b c"
  let ?b = "five_point_stencil b c d"
  let ?c = "five_point_stencil c d e"
  have split: "snd (five_point_chain (five_point_seam [a,b,c,d]) e) =
      snd (five_point_gate (fst (five_point_gate (fst (five_point_gate ?h ?a)) ?b)) ?c)"
    unfolding five_point_seam_def five_point_chain_def
    by (simp only: foldl_Cons foldl_Nil fst_conv snd_conv Let_def five_point_gate_local)
  show ?thesis by (simp only: split five_point_gate_local)
qed

definition five_point_ids :: "nat list" where
  "five_point_ids = [0,0,1,10,11,11,10,1,0,0,11,11,10,1,0,0,1,10,11,11,2,2,3,12,13,13,12,3,2,2,13,13,12,3,2,2,3,12,13,13,4,4,5,14,15,15,14,5,4,4,15,15,14,5,4,4,5,14,15,15,6,6,7,16,17,17,16,7,6,6,17,17,16,7,6,6,7,16,17,17,8,8,9,18,19,19,18,9,8,8,19,19,18,9,8,8,9,18,19,19]"

definition five_point_bytes :: "nat list" where
  "five_point_bytes = [0,0,0,0,0,0,5,0,5,0,1,1,1,1,1,1,6,1,6,1,2,2,2,2,2,2,7,2,7,2,3,3,3,3,3,3,8,3,8,3,4,4,4,4,4,4,9,4,9,4,5,0,5,0,5,5,5,5,5,5,6,1,6,1,6,6,6,6,6,6,7,2,7,2,7,7,7,7,7,7,8,3,8,3,8,8,8,8,8,8,9,4,9,4,9,9,9,9,9,9]"

definition five_point_byte :: "(nat \<times> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "five_point_byte s d = five_point_bytes ! (5*(five_point_ids ! (fst s + 10*snd s))+d div 2)"

lemma five_point_table_indices:
  "length five_point_ids=100 \<and> length five_point_bytes=100 \<and>
    list_all (\<lambda>r. r<20) five_point_ids"
  by (simp add: five_point_ids_def five_point_bytes_def)

lemma five_point_table_checked:
  "list_all (\<lambda>i. list_all (\<lambda>b.
    five_point_bytes ! (5*(five_point_ids ! i)+b) =
      snd (five_point_chain (i mod 10,i div 10) (2*b))) [0..<5]) [0..<100]"
  by (tactic \<open>simp_tac
    (Shared_Closed_Arithmetic.natural_context @{context} |> Simplifier.add_simps
      @{thms five_point_ids_def five_point_bytes_def five_point_chain_def five_point_gate_def
        list_all_Cons_iff list_all_Nil_iff upt_rec nth_Cons' fst_conv snd_conv Let_def}) 1\<close>)

lemma five_point_table_exact:
  assumes "fst s<10" "snd s<10" "d<10"
  shows "five_point_byte s d = snd (five_point_chain s d)"
proof -
  let ?index = "fst s+10*snd s"
  let ?b = "d div 2"
  have index: "?index<100" and b: "?b<5" using assms by presburger+
  have low: "?index mod 10=fst s" using assms by simp
  have high: "?index div 10=snd s" using assms by (simp add: add.commute mult.commute)
  have observed: "five_point_bytes ! (5*(five_point_ids ! ?index)+ ?b) =
      snd (five_point_chain (?index mod 10,?index div 10) (2*?b))"
    using five_point_table_checked index b by (simp add: list_all_iff)
  then show ?thesis unfolding five_point_byte_def
    by (simp only: low high prod.collapse five_point_chain_base[symmetric])
qed

lemma five_point_receiving_exact:
  assumes "a<10" "b<10" "c<10" "d<10" "e<10"
  shows "five_point_byte (five_point_seam [a,b,c,d]) e =
    five_point_stencil (five_point_stencil a b c)
      (five_point_stencil b c d) (five_point_stencil c d e)"
proof -
  have bounds: "fst (five_point_seam [a,b,c,d])<10 \<and> snd (five_point_seam [a,b,c,d])<10"
    unfolding five_point_seam_def by (rule five_point_fold_bounds) (use assms in simp_all)
  show ?thesis using five_point_table_exact assms(5) bounds
    by (simp add: five_point_chain_local)
qed

lemma five_point_equal_digit_distinct_outgoing_seams:
  "five_point_byte (0,0) 0 = five_point_byte (1,0) 0"
  "fst (five_point_chain (0,0) 0) = (0,0)"
  "fst (five_point_chain (1,0) 0) = (4,3)"
  by (simp_all add: five_point_byte_def five_point_ids_def five_point_bytes_def
    five_point_chain_def five_point_gate_def)

lemma five_point_value_below_width:
  assumes "reflected_decimal word"
  shows "decimal_lsd_value word < 10^length word"
  using assms
proof (induction word)
  case Nil
  then show ?case by simp
next
  case (Cons a word)
  have "a<10" "decimal_lsd_value word<10^length word"
    using Cons.prems Cons.IH by simp_all
  then have "a+10*decimal_lsd_value word<10*10^length word" by arith
  then show ?case by (simp add: power_Suc)
qed

definition five_point_receive :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_point_receive n center =
    five_point_byte (five_point_seam
      [five_point_digit n (center-2),five_point_digit n (center-1),
       five_point_digit n center,five_point_digit n (center+1)]) (five_point_digit n (center+2))"

theorem five_point_receive_physical_digit:
  assumes image: "five_point_image n" and center: "2\<le>k" "0<n div 10^(k+2)"
    and cut: "int i = int k + five_point_align (five_point_digit n 0)
      (five_point_digit n 1) (five_point_digit n 2)"
  shows "five_point_receive n k = five_point_digit (five_reverse_orbit 4 n) i"
proof -
  have npos: "n>0" using image by (simp add: five_point_image_def)
  obtain w where dec: "reflected_decimal w" and nonempty: "w\<noteq>[]"
    and high: "last w>0" and n: "decimal_lsd_value w=n"
    using five_point_has_canonical_word[OF npos] by blast
  have hd: "hd (rev w)\<noteq>0" using high nonempty by (simp add: hd_rev)
  have "dropWhile ((=)0) (rev w)=rev w" using hd by (cases "rev w") simp_all
  then have canonical: "reflected_trim_high w=w" by (simp add: reflected_trim_high_def)
  have inside: "k+2 < length w"
  proof (rule ccontr)
    assume "\<not> k+2 < length w"
    then have limit: "length w \<le> k+2" by arith
    have "10^length w \<le> (10::nat)^(k+2)" by (rule power_increasing[OF limit]) simp
    with center(2) five_point_value_below_width[OF dec] n show False by (simp add: div_eq_0_iff; arith)
  qed
  let ?w2 = "five_point_two_word w"
  let ?w4 = "five_point_two_word ?w2"
  let ?s = "reflected_padded_source w"
  let ?m = "reflected_padded_source ?w2"
  let ?t = "five_point_trim (?s 0) (?s 1)"
  let ?u = "five_point_trim (?m 0) (?m 1)"
  let ?j = "k+1-?t"
  have digit: "five_point_digit n z=?s z" for z
    using five_point_word_digit[OF dec, of z] n by simp
  have image2: "five_point_image (decimal_lsd_value ?w2)"
    by (rule five_point_two_image[OF dec canonical]) (simp only: n image)
  have dec2: "reflected_decimal ?w2" by (rule five_point_two_decimal[OF dec])
  have border: "five_point_border (?s 0) (?s 1)"
    using five_point_image_border[OF image] by (simp only: digit)
  have border2: "five_point_border (?m 0) (?m 1)"
    using five_point_image_border[OF image2] by (simp only: five_point_word_digit[OF dec2])
  have eta: "int i = int k + (2-int ?t-int ?u)"
    using cut five_point_width_transport[OF dec border]
    by (simp only: digit)
  have tb: "?t\<le>2" by (auto simp: five_point_trim_def)
  have j: "?j>0" "?j+?t=k+1" using tb center(1) by arith+
  have pos: "i>0"
    using cut center(1) five_point_alignment_bounds(1)[of "five_point_digit n 0"
        "five_point_digit n 1" "five_point_digit n 2"] by arith
  have coord: "i+?u=?j+1" using eta j(2) by (simp; arith)
  have a: "?m (?j-1) = five_point_stencil (?s (k-2)) (?s (k-1)) (?s k)"
  proof -
    have ae: "?j-1+?t=k" using j by arith
    have e: "?t\<ge>2" if "?j-1=0" using that ae center(1) by simp
    have edge: "reflected_M_digit 5 (\<lambda>i. reflected_E_digit 5 ?s (?t+i)) (?j-1) =
        five_point_stencil (?s (k-2)) (?s (k-1)) (?s k)" if zero: "?j-1=0"
    proof -
      have two: "?t=2" using e[OF zero] tb by arith
      have k: "k=2" using two ae zero by simp
      have inlet: "?s 0=0" "?s 1=1"
        using two by (auto simp: five_point_trim_def split: if_splits)
      show ?thesis
        apply (subst zero)
        apply (subst two)
        apply (subst k)
        using inlet by (simp add: k reflected_M_digit_def reflected_E_digit_def reflected_previous_def
          five_point_stencil_def numeral_2_eq_2 add.commute)
    qed
    show ?thesis
    proof (cases "?j-1=0")
      case True
      show ?thesis by (rule trans[OF five_point_two_projection[OF dec border refl] edge[OF True]])
    next
      case False
      have positive: "?j-1>0" using False by arith
      have lower: "2\<le>?j-1+?t" using ae center(1) by simp
      show ?thesis using five_point_two_interior[OF dec border positive lower refl]
        by (simp only: ae)
    qed
  qed
  have x: "k+1-2=k-1" "k+1-1=k" by arith+
  have lower: "2\<le>?j+?t" using j(2) center(1) by arith
  have b: "?m ?j = five_point_stencil (?s (k-1)) (?s k) (?s (k+1))"
    using five_point_two_interior[OF dec border j(1) lower refl] by (simp only: x j(2))
  have suc: "(?j+1)>0" "2\<le>?j+1+?t" using j lower by arith+
  have aligned: "?j+1+?t=k+2" using j(2) by arith
  have xs: "k+2-2=k" "k+2-1=k+1" by arith+
  have c: "?m (?j+1) = five_point_stencil (?s k) (?s (k+1)) (?s (k+2))"
    using five_point_two_interior[OF dec border suc refl] by (simp only: aligned xs)
  have lower2: "2\<le>i+?u" using coord j(1) by arith
  have offsets: "?j+1-2=?j-1" "?j+1-1=?j" by arith+
  have result: "reflected_padded_source ?w4 i =
    five_point_stencil (?m (?j-1)) (?m ?j) (?m (?j+1))"
    using five_point_two_interior[OF dec2 border2 pos lower2 refl] by (simp only: offsets coord)
  have small: "?s z<10" for z using digit[of z] by (simp add: five_point_digit_def)
  have physical_value: "decimal_lsd_value ?w4=five_reverse_orbit 4 n"
    using five_point_two_value[OF dec canonical] five_point_two_value[OF dec2 five_point_two_canonical] n
    by (simp add: numeral_eq_Suc)
  show ?thesis
    using five_point_receiving_exact[OF small[of "k-2"] small[of "k-1"] small[of k]
              small[of "k+1"] small[of "k+2"]]
      five_point_word_digit[OF five_point_two_decimal[OF dec2], of i] result
    by (simp only: five_point_receive_def digit a b c physical_value)
qed

lemma five_point_window_admitted:
  fixes n center :: nat
  assumes "2\<le>center"
  shows "10000\<le>n div 10^(center-2) \<longleftrightarrow> 0<n div 10^(center+2)"
proof -
  have split: "center+2=(center-2)+4" using assms by arith
  have base: "(10::nat)^(center+2)=10^(center-2)*10000"
    by (subst split) (simp add: power_add)
  have cut: "n div 10^(center+2) = (n div 10^(center-2)) div 10000"
    by (simp only: base div_mult2_eq)
  have test: "0 < (q::nat) div 10000 \<longleftrightarrow> 10000 \<le> q" for q
    by (simp only: neq0_conv[symmetric] div_eq_0_iff; simp; arith)
  show ?thesis by (simp only: cut test)
qed

lemma five_point_window_digit:
  assumes "j<5"
  shows "five_point_digit (n div 10^start mod 100000) j = five_point_digit n (start+j)"
proof -
  let ?w = "n div 10^start"
  let ?p = "(10::nat)^j"
  let ?m = "?p*10"
  have factor: "?m dvd (10::nat)^5"
  proof -
    have ex: "5=j+1+(4-j)" using assms by arith
    have "(10::nat)^5=10^(j+1+(4-j))" by (rule arg_cong[OF ex])
    also have "\<dots>=?m*10^(4-j)" by (simp add: power_add mult.commute)
    finally show ?thesis by (rule dvdI)
  qed
  have factor': "?m dvd (100000::nat)" using factor by simp
  have observe: "x div ?p mod 10 = (x mod ?m) div ?p" for x
  proof -
    have "x mod ?m=?p*(x div ?p mod 10)+x mod ?p" by (rule mod_mult2_eq)
    then show ?thesis by (simp add: add.commute)
  qed
  have clip: "(?w mod 100000) mod ?m = ?w mod ?m" by (rule mod_mod_cancel[OF factor'])
  have clock: "?w div ?p = n div 10^(start+j)" by (simp add: div_mult2_eq power_add)
  have "(?w mod 100000) div ?p mod 10 = ?w div ?p mod 10"
    by (simp only: observe clip)
  then show ?thesis by (simp only: five_point_digit_def clock)
qed

lemma five_point_budget:
  assumes "n<(2::nat)^bits"
  shows "five_reverse_orbit t n < 2^(bits+6*t)"
  using assms
proof (induction t)
  case 0
  then show ?case by simp
next
  case (Suc t)
  let ?x = "five_reverse_orbit t n"
  have scale: "(2::nat)^(bits+6*Suc t) = 64*2^(bits+6*t)"
    by (simp add: power_add algebra_simps)
  show ?case
  proof (cases "?x=0")
    case True
    then show ?thesis by (simp add: five_reverse_step_def decimal_reverse.simps)
  next
    case False
    then have "five_reverse_step ?x < 64*?x"
      by (intro five_reverse_step_six_bit_growth) simp
    with Suc.IH[OF Suc.prems] show ?thesis by (simp only: scale five_reverse_orbit.simps; arith)
  qed
qed

ML \<open>
  val checked = @{thms five_point_image_exact five_point_image_low_border five_point_width_transport
     five_point_stencil_stage_join five_stage_equal_digit_different_seam
     five_point_two_stages_physical
     five_point_table_checked five_point_equal_digit_distinct_outgoing_seams
     five_point_receive_physical_digit five_point_window_admitted five_point_window_digit five_point_budget};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted five-reversal point receiving proof";
\<close>

end
