theory Five_Reverse_Ordered_Wake
  imports Five_Reverse_Physical_Interior_Readout
begin

text \<open>The following finite source grammar has a two-digit ordered seam.
It consumes two actual clear cells per pair; exhausting the clear budget
provides no next-step authority. The high suffix remains an arbitrary
physical source and is not an infinite clear exterior.\<close>

fun five_wake_scan :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<times> (nat \<times> nat)" where
  "five_wake_scan a b [] = ([], (a,b))"
| "five_wake_scan a b (c#cs) =
    (let result = five_wake_scan b c cs in
      (five_point_stencil a b c # fst result, snd result))"

lemma five_wake_scan_append:
  "five_wake_scan a b (xs@ys) =
    (let first = five_wake_scan a b xs;
         second = five_wake_scan (fst (snd first)) (snd (snd first)) ys
     in (fst first @ fst second, snd second))"
  by (induction xs arbitrary: a b) (simp_all add: Let_def split: prod.splits)

lemma five_wake_scan_length [simp]:
  "length (fst (five_wake_scan a b xs)) = length xs"
  by (induction xs arbitrary: a b) (simp_all add: Let_def split: prod.splits)

definition five_wake_A :: "nat list" where
  "five_wake_A = [3,2,9,6,6,6]"
definition five_wake_L :: "nat list" where
  "five_wake_L = [7,0]"
definition five_wake_word :: "nat list" where
  "five_wake_word = five_wake_A @ five_wake_L"

lemma five_wake_block:
  "five_wake_scan 7 0 five_wake_word = (five_wake_L @ five_wake_A,(7,0))"
  by (simp add: five_wake_word_def five_wake_A_def five_wake_L_def
      five_point_stencil_def Let_def)

lemma five_wake_clear:
  "five_wake_scan 3 3 (replicate n 3) = (replicate n 3,(3,3))"
  by (induction n) (simp_all add: five_point_stencil_def Let_def)

lemma five_wake_blocks:
  "five_wake_scan 7 0 (concat (replicate n five_wake_word)) =
    (concat (replicate n (five_wake_L @ five_wake_A)),(7,0))"
  by (induction n)
    (simp_all add: five_wake_scan_append five_wake_block Let_def)

lemma five_wake_conjugate:
  "concat (replicate n (five_wake_L @ five_wake_A)) @ five_wake_L =
    five_wake_L @ concat (replicate n five_wake_word)"
  by (induction n) (simp_all add: five_wake_word_def append_assoc)

lemma five_wake_blocks_clear:
  "five_wake_scan 7 0 (concat (replicate n five_wake_word) @
      [3,3] @ replicate m 3) =
    (five_wake_L @ concat (replicate n five_wake_word) @ replicate m 3,(3,3))"
proof -
  have first: "five_wake_scan 7 0 ([3,3] @ replicate m 3) = (five_wake_L @ replicate m 3,(3,3))"
    by (simp add: five_wake_L_def five_point_stencil_def Let_def five_wake_clear)
  note link = arg_cong[OF five_wake_conjugate[of n], where f="\<lambda>w. w @ replicate m 3"]
  show ?thesis
    apply (subst five_wake_scan_append)
    using link by (simp only: five_wake_blocks first Let_def fst_conv snd_conv append_assoc)
qed

definition five_wake_edge :: "nat \<Rightarrow> nat list" where
  "five_wake_edge p =
    [[5,1,2,9,6,6,6,7,0], [0,6,2] @ five_wake_word, [5,6,5,0] @ five_wake_word,
      [0,1,4,6,7,0] @ five_wake_word, [5,8,6,6,7,0] @ five_wake_word,
      [0,6,9,6,6,6,7,0] @ five_wake_word] ! p"

definition five_wake_trim :: "nat \<Rightarrow> nat" where
  "five_wake_trim p = [0,1,0,2,0,1] ! p"

lemma five_wake_phase_cases:
  fixes p :: nat
  assumes "p < 6"
  shows "p=0 \<or> p=1 \<or> p=2 \<or> p=3 \<or> p=4 \<or> p=5"
  using assms by arith

lemma five_wake_edge_scan:
  assumes "p < 6"
  shows "five_wake_scan 0 0 (five_wake_edge p) =
    (replicate (five_wake_trim p) 0 @
      take (length (five_wake_edge ((p+1) mod 6))-2)
        (five_wake_edge ((p+1) mod 6)) @
      (if p=5 then five_wake_L @ five_wake_A else []), (7,0))"
proof -
  have two: "replicate 2 (0::nat) = [0,0]" by (simp add: numeral_eq_Suc)
  show ?thesis using five_wake_phase_cases[OF assms]
    by (elim disjE; simp add: five_wake_edge_def five_wake_trim_def five_wake_word_def
        five_wake_A_def five_wake_L_def five_point_stencil_def Let_def two)
qed

lemma five_wake_edge_end:
  assumes "p < 6"
  shows "take (length (five_wake_edge p)-2) (five_wake_edge p) @ five_wake_L = five_wake_edge p"
  using five_wake_phase_cases[OF assms]
  by (elim disjE; simp add: five_wake_edge_def five_wake_word_def five_wake_A_def five_wake_L_def)

lemma five_wake_edge_trim:
  assumes "p < 6"
  shows "five_point_trim (five_wake_edge p ! 0) (five_wake_edge p ! 1) = five_wake_trim p"
  using five_wake_phase_cases[OF assms]
  by (elim disjE; simp add: five_wake_edge_def five_wake_trim_def five_wake_word_def
      five_wake_A_def five_wake_L_def five_point_trim_def)

theorem five_wake_finite_scan:
  assumes phase: "p < 6"
  shows "five_wake_scan 0 0
      (five_wake_edge p @ concat (replicate k five_wake_word) @ [3,3] @ replicate m 3) =
    (replicate (five_wake_trim p) 0 @ five_wake_edge ((p+1) mod 6) @
      concat (replicate (k + (if p=5 then 1 else 0)) five_wake_word) @ replicate m 3,(3,3))"
proof -
  have next_phase: "(p+1) mod 6 < 6" by simp
  have finish: "take (length (five_wake_edge ((p+1) mod 6))-2)
      (five_wake_edge ((p+1) mod 6)) @ five_wake_L = five_wake_edge ((p+1) mod 6)"
    by (rule five_wake_edge_end[OF next_phase])
  let ?E = "five_wake_edge ((p+1) mod 6)"
  let ?U = "take (length ?E - 2) ?E"
  let ?R = "concat (replicate k five_wake_word) @ replicate m 3"
  have rest: "?U @ (if p=5 then five_wake_L @ five_wake_A else []) @ five_wake_L @ ?R =
      ?E @ concat (replicate (k + (if p=5 then 1 else 0)) five_wake_word) @ replicate m 3"
  proof (cases "p=5")
    case True
    have suffix: "?U @ five_wake_L @ five_wake_word @ ?R = ?E @ five_wake_word @ ?R"
      by (subst append_assoc[symmetric], subst finish, rule refl)
    show ?thesis using True suffix by (simp add: five_wake_word_def append_assoc)
  next
    case False
    have suffix: "?U @ five_wake_L @ ?R = ?E @ ?R"
      by (subst append_assoc[symmetric], subst finish, rule refl)
    show ?thesis using False suffix by simp
  qed
  show ?thesis
    apply (subst five_wake_scan_append)
    apply (simp only: five_wake_edge_scan[OF phase] Let_def fst_conv snd_conv five_wake_blocks_clear)
    by (simp only: append_assoc rest)
qed

lemma five_wake_scan_digit:
  assumes "i < length xs"
  shows "fst (five_wake_scan a b xs) ! i =
    five_point_stencil (if i=0 then a else if i=1 then b else xs ! (i-2))
      (if i=0 then b else xs ! (i-1)) (xs ! i)"
  using assms
proof (induction xs arbitrary: a b i)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  show ?case
  proof (cases i)
    case 0 then show ?thesis by (simp add: Let_def split: prod.splits)
  next
    case (Suc j)
    have less: "j < length cs" using Suc Cons.prems by simp
    note digit = Cons.IH[OF less, of b c]
    show ?thesis using Suc digit
      by (cases j) (simp_all add: Let_def numeral_eq_Suc)
  qed
qed

lemma five_wake_scan_fringe:
  assumes "i < length xs"
  shows "fst (five_wake_scan 0 0 xs) ! i = five_clearance_step (fringe_cell xs) (int i)"
proof -
  have read_back: "fringe_cell xs (int i - int d) =
      (if i < d then 0 else xs ! (i-d))" for d :: nat
  proof (cases "i < d")
    case True then show ?thesis by (simp add: fringe_cell_def)
  next
    case False
    have inside: "i-d < length xs" using assms by arith
    have offset: "int i - int d = int (i-d)" using False by simp
    show ?thesis by (simp only: offset fringe_cell_nat reflected_padded_source_def
        inside False if_True if_False)
  qed
  have prev: "i < 2 \<longleftrightarrow> i=0 \<or> i=1" by arith
  show ?thesis
    unfolding five_clearance_step_def
    using five_wake_scan_digit[OF assms, of 0 0] read_back[of 0] read_back[of 1] read_back[of 2] assms
    by (cases "i=0"; cases "i=1"; simp add: prev)
qed

theorem five_wake_finite_physical:
  fixes p k m :: nat and suffix :: "nat list"
  fixes source target w :: "nat list"
  defines "source \<equiv> five_wake_edge p @ concat (replicate k five_wake_word) @ [3,3] @ replicate m 3"
    and "target \<equiv> five_wake_edge ((p+1) mod 6) @
      concat (replicate (k + (if p=5 then 1 else 0)) five_wake_word) @ replicate m 3"
    and "w \<equiv> source @ suffix"
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and actual_trim: "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) = five_wake_trim p"
    and j: "j < length target"
  shows "fringe_cell (five_point_two_word w) (int j) = target ! j"
proof -
  have scan: "five_wake_scan 0 0 source = (replicate (five_wake_trim p) 0 @ target,(3,3))"
    unfolding source_def target_def by (rule five_wake_finite_scan[OF phase])
  have lengths: "length source = five_wake_trim p + length target"
    using arg_cong[OF scan, where f="\<lambda>q. length (fst q)"] by simp
  have index: "j + five_wake_trim p < length source" using j lengths by arith
  have source_scan: "fst (five_wake_scan 0 0 source) ! (j + five_wake_trim p) = target ! j"
    using scan j by (simp add: nth_append)
  have source_prefix: "fst (five_wake_scan 0 0 w) ! (j + five_wake_trim p) = target ! j"
    unfolding w_def using source_scan index
    by (simp add: five_wake_scan_append Let_def nth_append split: prod.splits)
  have within: "j + five_wake_trim p < length w" using index unfolding w_def by simp
  have raw: "five_clearance_step (fringe_cell w) (int (j + five_wake_trim p)) = target ! j"
    using five_wake_scan_fringe[OF within] source_prefix by simp
  show ?thesis
    using fringe_two_word[OF dec border actual_trim[symmetric], of "int j"] raw
    by (simp add: five_clearance_step_def algebra_simps)
qed

text \<open>A finite issued source includes one additional clear sentinel. It
keeps the final prefix visible through high-zero normalization; the clear
budget is consumed rather than assumed anew at every physical step.\<close>

definition five_wake_issued :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "five_wake_issued p k h = five_wake_edge p @ concat (replicate k five_wake_word) @
    replicate (2*h+1) 3"

lemma five_wake_issued_border_trim:
  assumes phase: "p < 6" and source: "w = five_wake_issued p k h @ suffix"
  shows "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1) \<and>
    five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) = five_wake_trim p"
  using five_wake_phase_cases[OF phase] source
  by (elim disjE; simp_all add: five_wake_issued_def five_wake_edge_def five_wake_trim_def
      five_wake_word_def five_wake_A_def five_wake_L_def five_point_border_def five_point_trim_def
      reflected_padded_source_def)

lemma five_wake_prefix_from_fringe:
  fixes target word :: "nat list"
  assumes nonempty: "target \<noteq> []" and final_digit: "last target \<noteq> 0"
    and cells: "\<And>j. j < length target \<Longrightarrow> fringe_cell word (int j) = target ! j"
  shows "\<exists>suffix. word = target @ suffix"
proof -
  have positive: "0 < length target" using nonempty by simp
  have index: "length target - 1 < length target" using positive by arith
  have live: "fringe_cell word (int (length target - 1)) \<noteq> 0"
    using cells[OF index] final_digit nonempty by (simp add: last_conv_nth)
  have length: "length target \<le> length word"
  proof (rule ccontr)
    assume "\<not> length target \<le> length word"
    then have "\<not> (0 \<le> int (length target-1) \<and>
        int (length target-1) < int (length word))" using positive by simp
    then show False using fringe_cell_outside[of "int (length target-1)" word] live by blast
  qed
  have prefix: "take (length target) word = target"
  proof (rule nth_equalityI)
    show "length (take (length target) word) = length target" using length by simp
    fix j assume "j < length (take (length target) word)"
    then have j: "j < length target" by simp
    have "j < length word" using j length by arith
    with cells[OF j] j show "take (length target) word ! j = target ! j"
      by (simp add: fringe_cell_nat reflected_padded_source_def)
  qed
  show ?thesis using append_take_drop_id[of "length target" word] prefix by metis
qed

lemma five_wake_issued_step:
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and source: "w = five_wake_issued p k (Suc h) @ suffix"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @ tail"
proof -
  let ?m = "2*h+1"
  let ?source = "five_wake_edge p @ concat (replicate k five_wake_word) @ [3,3] @ replicate ?m 3"
  let ?target = "five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h"
  have count: "2 * Suc h + 1 = 2 + ?m" by arith
  have two: "replicate 2 (3::nat) = [3,3]" by (simp add: numeral_eq_Suc)
  have clear: "replicate (2 * Suc h + 1) (3::nat) = [3,3] @ replicate ?m 3"
    by (simp only: count replicate_add two)
  have split: "w = ?source @ suffix"
    using source by (simp only: five_wake_issued_def clear append_assoc)
  have target: "?target = five_wake_edge ((p+1) mod 6) @
      concat (replicate (k + (if p=5 then 1 else 0)) five_wake_word) @ replicate ?m 3"
    by (simp only: five_wake_issued_def)
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and trim: "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) = five_wake_trim p"
    using five_wake_issued_border_trim[OF phase source] by blast+
  have cells: "fringe_cell (five_point_two_word w) (int j) = ?target ! j" if j: "j < length ?target" for j
    using dec border trim j
    unfolding split target
    by (rule five_wake_finite_physical[OF phase])
  have nonempty: "?target \<noteq> []" and final_digit: "last ?target \<noteq> 0"
    by (simp_all add: five_wake_issued_def last_append)
  show ?thesis by (rule five_wake_prefix_from_fringe[OF nonempty final_digit cells])
qed

theorem five_wake_issued_horizon:
  fixes p k T :: nat and w suffix :: "nat list"
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and source: "w = five_wake_issued p k T @ suffix"
    and time: "t \<le> T"
  shows "\<exists>tail. (five_point_two_word ^^ t) w =
    five_wake_issued ((p+t) mod 6) (k+(p+t) div 6) (T-t) @ tail"
  using time
proof (induction t)
  case 0
  show ?case using source phase by simp
next
  case (Suc t)
  have before: "t \<le> T" and less: "t < T" using Suc.prems by simp_all
  obtain tail where current: "(five_point_two_word ^^ t) w =
      five_wake_issued ((p+t) mod 6) (k+(p+t) div 6) (T-t) @ tail"
    using Suc.IH[OF before] by blast
  have decimal: "reflected_decimal ((five_point_two_word ^^ t) w)"
  proof (induction t)
    case 0 show ?case by (simp add: dec)
  next
    case (Suc t) show ?case by (simp add: five_point_two_decimal Suc.IH)
  qed
  have rest: "T-t = Suc (T-Suc t)" using less by arith
  have issued: "(five_point_two_word ^^ t) w =
      five_wake_issued ((p+t) mod 6) (k+(p+t) div 6) (Suc (T-Suc t)) @ tail"
    using current rest by simp
  have pbound: "(p+t) mod 6 < 6" by simp
  obtain tail' where successor: "five_point_two_word ((five_point_two_word ^^ t) w) =
      five_wake_issued ((((p+t) mod 6)+1) mod 6)
        (k+(p+t) div 6 + (if (p+t) mod 6=5 then 1 else 0)) (T-Suc t) @ tail'"
    using five_wake_issued_step[OF pbound decimal issued] by blast
  have phase_step: "(((p+t) mod 6)+1) mod 6 = (p+Suc t) mod 6" by presburger
  have block_step: "(p+t) div 6 + (if (p+t) mod 6=5 then 1 else 0) = (p+Suc t) div 6"
    by presburger
  show ?case
    by (rule exI[of _ tail']) (use successor in
        \<open>simp only: funpow.simps comp_apply phase_step block_step add.assoc\<close>)
qed

text \<open>The wake issues the low border and its crop. The opposite face
and both intermediate carry digits remain readings from the actual physical
source; they are not inferred from the wake prefix.\<close>

lemma five_wake_border_image:
  assumes dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "five_point_image (decimal_lsd_value w)"
proof -
  let ?n = "decimal_lsd_value w"
  let ?a = "reflected_padded_source w 0"
  let ?b = "reflected_padded_source w 1"
  have first: "?n mod 10 = ?a" and second: "?n div 10 mod 10 = ?b"
    using five_point_word_digit[OF dec, of 0] five_point_word_digit[OF dec, of 1]
    by (simp_all add: five_point_digit_def)
  have digits: "five_point_border (?n mod 10) (?n div 10 mod 10)"
    using border by (simp only: first second)
  have d: "(5::nat) dvd 10" by simp
  have "(?n mod 10) mod 5 = 0" using digits by (auto simp: five_point_border_def)
  then have five: "?n mod 5 = 0" by (simp only: mod_mod_cancel[OF d])
  have r1: "?n mod 50 = 5*(?n div 5 mod 10)"
    using mod_mult2_eq[of ?n 5 10] five by simp
  have r2: "?n mod 50 = 10*((?n div 10 mod 10) mod 5)+?n mod 10"
    using mod_mult2_eq[of ?n 10 5] by (simp add: mod_mod_cancel[OF d])
  have units: "a=5 \<or> a=0 \<and> b\<noteq>0 \<and> b\<noteq>5 \<Longrightarrow>
    b < 10 \<Longrightarrow> 10 * (b mod 5) + (a::nat) \<noteq> 0" for a b :: nat
  proof -
    assume choice: "a=5 \<or> a=0 \<and> b\<noteq>0 \<and> b\<noteq>5" and bound: "b < 10"
    show "10 * (b mod 5) + a \<noteq> 0"
    proof (cases "a=5")
      case True then show ?thesis by simp
    next
      case False
      have a: "a=0" and nz: "b\<noteq>0" and nf: "b\<noteq>5" using choice False by blast+
      have remainder: "b mod 5 \<noteq> 0"
      proof
        assume zero: "b mod 5 = 0"
        have qbound: "b div 5 < 2" using bound by (simp add: div_less_iff_less_mult)
        have qcases: "b div 5 = 0 \<or> b div 5 = 1" using qbound by arith
        have split: "b div 5 * 5 + b mod 5 = b" by (rule div_mult_mod_eq)
        show False using qcases split zero nz nf by auto
      qed
      show ?thesis using a remainder by simp
    qed
  qed
  have nonzero: "?n mod 50 \<noteq> 0"
    unfolding r2 by (rule units[OF digits[unfolded five_point_border_def]]) simp
  have positive: "0 < ?n" using nonzero by (cases "?n") auto
  show ?thesis using five positive nonzero r1 unfolding five_point_image_def by auto
qed

theorem five_wake_physical_ordered_faces:
  fixes p k T t j :: nat and w suffix :: "nat list" and x :: int
    and current middle :: "nat list" and trim :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued p k T @ suffix"
    and time: "t < T" and positive: "0 < j"
    and cut: "2 \<le> j + five_wake_trim ((p+t) mod 6)"
  defines "current \<equiv> (five_point_two_word ^^ t) w"
    and "middle \<equiv> reflected_physical_word 5 current"
    and "trim \<equiv> five_wake_trim ((p+t) mod 6)"
  shows "five_point_border (reflected_padded_source current 0) (reflected_padded_source current 1)"
    "five_point_trim (reflected_padded_source current 0) (reflected_padded_source current 1) = trim"
    "reflected_padded_source (five_point_two_word current) j =
      5 * (five_stage_digit (reflected_padded_source current (j+trim-1))
        (reflected_padded_source current (j+trim)) mod 2) +
      five_stage_digit (reflected_padded_source current (j+trim-2))
        (reflected_padded_source current (j+trim-1)) div 2"
    "fringe_cell middle x =
      5*(fringe_cell current (int (length current)-1-x) mod 2) +
        fringe_cell current (int (length current)-x) div 2"
    "int (length (five_point_two_word current)) = int (length current) + 2 - int trim -
      int (five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1))"
proof -
  let ?phase = "(p+t) mod 6"
  have phase_bound: "?phase < 6" by simp
  have bound: "t \<le> T" using time by simp
  obtain rest where issued: "current =
      five_wake_issued ?phase (k+(p+t) div 6) (T-t) @ rest"
    using five_wake_issued_horizon[OF phase dec source bound] unfolding current_def by blast
  have current_dec: "reflected_decimal current"
    unfolding current_def
  proof (induction t)
    case 0 show ?case by (simp add: dec)
  next
    case (Suc t) show ?case by (simp add: five_point_two_decimal Suc.IH)
  qed
  have canonical_iterate: "reflected_trim_high ((five_point_two_word ^^ n) w) =
      (five_point_two_word ^^ n) w" for n :: nat
    by (cases n) (simp_all add: canonical five_point_two_canonical)
  have current_canonical: "reflected_trim_high current = current"
    unfolding current_def by (rule canonical_iterate)
  have border: "five_point_border (reflected_padded_source current 0) (reflected_padded_source current 1)"
    and actual: "five_point_trim (reflected_padded_source current 0) (reflected_padded_source current 1) = trim"
    using five_wake_issued_border_trim[OF phase_bound issued] unfolding trim_def by blast+
  show "five_point_border (reflected_padded_source current 0) (reflected_padded_source current 1)" by (rule border)
  show "five_point_trim (reflected_padded_source current 0) (reflected_padded_source current 1) = trim" by (rule actual)
  show "reflected_padded_source (five_point_two_word current) j =
      5 * (five_stage_digit (reflected_padded_source current (j+trim-1))
        (reflected_padded_source current (j+trim)) mod 2) +
      five_stage_digit (reflected_padded_source current (j+trim-2))
        (reflected_padded_source current (j+trim-1)) div 2"
    by (rule five_point_two_stages_physical[OF current_dec border positive _ actual[symmetric]])
      (use cut in \<open>simp only: trim_def\<close>)
  show "fringe_cell middle x =
      5*(fringe_cell current (int (length current)-1-x) mod 2) +
        fringe_cell current (int (length current)-x) div 2"
    unfolding middle_def by (rule fringe_step_five[OF current_dec])
  have image: "five_point_image (decimal_lsd_value current)"
    by (rule five_wake_border_image[OF current_dec border])
  have middle_dec: "reflected_decimal middle"
    unfolding middle_def by (rule five_point_physical_decimal[OF current_dec])
  have middle_image: "five_point_image (decimal_lsd_value middle)"
    unfolding middle_def by (rule fringe_image_step[OF current_dec current_canonical image])
  have middle_border: "five_point_border (reflected_padded_source middle 0) (reflected_padded_source middle 1)"
    by (rule fringe_image_border[OF middle_dec middle_image])
  have first_width: "int (length middle) = int (length current) + 1 - int trim"
    using fringe_step_width[OF current_dec border] actual unfolding middle_def by simp
  have second_width: "int (length (five_point_two_word current)) = int (length middle) + 1 -
      int (five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1))"
    using fringe_step_width[OF middle_dec middle_border] unfolding middle_def five_point_two_word_def .
  show "int (length (five_point_two_word current)) = int (length current) + 2 - int trim -
      int (five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1))"
    using first_width second_width by linarith
qed

text \<open>The closed prefix effect accounts for the full wake budget. One clear digit is reserved for
the final physical sentinel. Admission remains bound to the actual source.\<close>

definition five_wake_clear_effect :: blank_ledger where
  "five_wake_clear_effect = \<lparr>blank_delta = -2, blank_minimum = -2, blank_maximum = 0\<rparr>"

lemma five_wake_clear_effect_admitted:
  "blank_ledger_admitted five_wake_clear_effect"
  by (simp add: blank_ledger_admitted_def five_wake_clear_effect_def)

lemma five_wake_clear_prefix_minimum:
  "blank_minimum (blank_ledger_repeat t five_wake_clear_effect) = -2 * int t"
proof -
  have exact: "blank_delta (blank_ledger_repeat t five_wake_clear_effect) = -2 * int t \<and>
      blank_minimum (blank_ledger_repeat t five_wake_clear_effect) = -2 * int t"
  proof (induction t)
    case 0
    show ?case by (simp add: blank_ledger_identity_def)
  next
    case (Suc n)
    have step: "-2 * int (Suc n) = -2 * int n + (-2)" by (simp add: algebra_simps)
    have delta: "blank_delta (blank_ledger_repeat n five_wake_clear_effect) = -2 * int n"
      and low: "blank_minimum (blank_ledger_repeat n five_wake_clear_effect) = -2 * int n"
      using Suc.IH by blast+
    have d: "blank_delta five_wake_clear_effect = -2"
      and m: "blank_minimum five_wake_clear_effect = -2"
      by (simp_all add: five_wake_clear_effect_def)
    show ?case by (simp add: blank_ledger_then_def delta low d m step min_def algebra_simps)
  qed
  show ?thesis using exact by blast
qed

lemma five_wake_clear_guard_iff:
  "0 \<le> int clearance - 1 + blank_minimum (blank_ledger_repeat T five_wake_clear_effect) \<longleftrightarrow>
    2 * int T + 1 \<le> int clearance"
  by (simp only: five_wake_clear_prefix_minimum; linarith)

lemma five_wake_clear_admitted_prefix:
  assumes budget: "2*T+1 \<le> clearance" and time: "t \<le> T"
  shows "0 \<le> int clearance - 1 + blank_minimum (blank_ledger_repeat t five_wake_clear_effect)"
proof -
  have "int t \<le> int T" using time by simp
  moreover have "2 * int T + 1 \<le> int clearance" using budget by simp
  ultimately show ?thesis by (simp only: five_wake_clear_prefix_minimum; linarith)
qed

theorem five_wake_source_admitted_faces:
  fixes clearance T t j :: nat and w suffix current middle :: "nat list" and trim :: nat and x :: int
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_edge 0 @ replicate clearance 3 @ suffix"
    and budget: "2*T+1 \<le> clearance" and time: "t < T" and positive: "0 < j"
    and cut: "2 \<le> j + five_wake_trim (t mod 6)"
  defines "current \<equiv> (five_point_two_word ^^ t) w"
    and "middle \<equiv> reflected_physical_word 5 current"
    and "trim \<equiv> five_wake_trim (t mod 6)"
  shows "0 \<le> int clearance - 1 + blank_minimum (blank_ledger_repeat t five_wake_clear_effect)"
    "\<exists>tail. current = five_wake_issued (t mod 6) (t div 6) (T-t) @ tail"
    "reflected_padded_source (five_point_two_word current) j =
      5 * (five_stage_digit (reflected_padded_source current (j+trim-1))
        (reflected_padded_source current (j+trim)) mod 2) +
      five_stage_digit (reflected_padded_source current (j+trim-2))
        (reflected_padded_source current (j+trim-1)) div 2"
    "fringe_cell middle x =
      5*(fringe_cell current (int (length current)-1-x) mod 2) +
        fringe_cell current (int (length current)-x) div 2"
    "int (length (five_point_two_word current)) = int (length current) + 2 - int trim -
      int (five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1))"
proof -
  have phase: "(0::nat) < 6" by simp
  have split_count: "clearance = (2*T+1) + (clearance-(2*T+1))" using budget by arith
  have clear: "replicate clearance (3::nat) =
      replicate (2*T+1) 3 @ replicate (clearance-(2*T+1)) 3"
    by (subst split_count) (rule replicate_add)
  have issued: "w = five_wake_issued 0 0 T @ (replicate (clearance-(2*T+1)) 3 @ suffix)"
    using source by (simp only: five_wake_issued_def clear replicate_0 concat.simps append_Nil append_assoc)
  have bound: "t \<le> T" using time by simp
  show "0 \<le> int clearance - 1 + blank_minimum (blank_ledger_repeat t five_wake_clear_effect)"
    by (rule five_wake_clear_admitted_prefix[OF budget bound])
  show "\<exists>tail. current = five_wake_issued (t mod 6) (t div 6) (T-t) @ tail"
    using five_wake_issued_horizon[OF phase dec issued bound] unfolding current_def by simp
  have legal: "2 \<le> j + five_wake_trim ((0+t) mod 6)" using cut by simp
  note physical = five_wake_physical_ordered_faces[OF phase dec canonical issued time positive legal]
  show "reflected_padded_source (five_point_two_word current) j =
      5 * (five_stage_digit (reflected_padded_source current (j+trim-1))
        (reflected_padded_source current (j+trim)) mod 2) +
      five_stage_digit (reflected_padded_source current (j+trim-2))
        (reflected_padded_source current (j+trim-1)) div 2" using physical(3) by (simp only: current_def middle_def trim_def add_0_left)
  show "fringe_cell middle x =
      5*(fringe_cell current (int (length current)-1-x) mod 2) +
        fringe_cell current (int (length current)-x) div 2" using physical(4)[where x=x] by (simp only: current_def middle_def trim_def add_0_left)
  show "int (length (five_point_two_word current)) = int (length current) + 2 - int trim -
      int (five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1))"
    using physical(5) by (simp only: current_def middle_def trim_def add_0_left)
qed

lemma five_wake_six_pair_crop:
  "(\<Sum>i<6. int (five_wake_trim (i mod 6))) = 4"
proof -
  have expand: "(\<Sum>j<numeral k. f j) =
      (\<Sum>j<pred_numeral k. f j) + f (pred_numeral k)" for k and f :: "nat \<Rightarrow> int"
    by (subst numeral_eq_Suc, rule sum.lessThan_Suc)
  have one: "(\<Sum>j<(1::nat). f j) = f 0" for f :: "nat \<Rightarrow> int"
    by (simp add: sum.lessThan_Suc)
  show ?thesis by (simp add: expand one five_wake_trim_def)
qed

text \<open>The opposite physical face can remove two digits: in particular,
an intermediate low pair 0,1 has trim two.  Thus the six-pair width
estimate uses the full trim bound, and does not assume a high-face return.\<close>

theorem five_wake_six_pair_width_noncontact:
  fixes w suffix :: "nat list" and clearance :: nat
  assumes dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_edge 0 @ replicate clearance 3 @ suffix"
    and budget: "13 \<le> clearance"
    and high: "suffix \<noteq> []"
  shows "int (length w) - 4 \<le> int (length ((five_point_two_word ^^ 6) w))"
    "int (length ((five_point_two_word ^^ 6) w)) \<le> int (length w) + 8"
    "int (length (five_wake_edge 0) + clearance) - 4 <
       int (length ((five_point_two_word ^^ 6) w))"
proof -
  let ?W = "\<lambda>t. int (length ((five_point_two_word ^^ t) w))"
  have budget6: "2*6+1 \<le> clearance" using budget by simp
  have step: "?W t - int (five_wake_trim (t mod 6)) \<le> ?W (Suc t) \<and>
      ?W (Suc t) \<le> ?W t + 2 - int (five_wake_trim (t mod 6))"
    if time: "t < 6" for t :: nat
  proof -
    have law: "?W (Suc t) = ?W t + 2 - int (five_wake_trim (t mod 6)) -
        int (five_point_trim
          (reflected_padded_source (reflected_physical_word 5 ((five_point_two_word ^^ t) w)) 0)
          (reflected_padded_source (reflected_physical_word 5 ((five_point_two_word ^^ t) w)) 1))"
      using five_wake_source_admitted_faces(5)[where j=2,
          OF dec canonical source budget6 time]
      by (simp only: funpow.simps comp_apply; simp)
    have trim_bound: "five_point_trim a b \<le> 2" for a b
      by (simp add: five_point_trim_def)
    note bound = trim_bound[of
        "reflected_padded_source (reflected_physical_word 5 ((five_point_two_word ^^ t) w)) 0"
        "reflected_padded_source (reflected_physical_word 5 ((five_point_two_word ^^ t) w)) 1"]
    show ?thesis using law bound by linarith
  qed
  let ?loss = "\<lambda>n. \<Sum>t<n. int (five_wake_trim (t mod 6))"
  have prefix: "?W 0 - ?loss n \<le> ?W n \<and> ?W n \<le> ?W 0 + 2 * int n - ?loss n"
    if "n \<le> 6" for n :: nat
    using that
  proof (induction n)
    case 0 then show ?case by simp
  next
    case (Suc n)
    have time: "n < 6" using Suc.prems by simp
    have prev: "n \<le> 6" using time by simp
    have loss: "?loss (Suc n) = ?loss n + int (five_wake_trim (n mod 6))"
      by (rule sum.lessThan_Suc)
    have count: "int (Suc n) = int n + 1" by simp
    note lower = conjunct1[OF Suc.IH[OF prev]] and upper = conjunct2[OF Suc.IH[OF prev]]
    note lo = conjunct1[OF step[OF time]] and hi = conjunct2[OF step[OF time]]
    show ?case
      unfolding loss count
    proof (rule conjI)
      show "?W 0 - (?loss n + int (five_wake_trim (n mod 6))) \<le> ?W (Suc n)"
        using lower lo by linarith
      show "?W (Suc n) \<le> ?W 0 + 2 * (int n + 1) - (?loss n + int (five_wake_trim (n mod 6)))"
      proof -
        have "?W (Suc n) \<le> ?W n + 2 - int (five_wake_trim (n mod 6))" by (rule hi)
        also have "... \<le> (?W 0 + 2 * int n - ?loss n) + 2 - int (five_wake_trim (n mod 6))"
          by (rule diff_right_mono, rule add_right_mono, rule upper)
        also have "... = ?W 0 + 2 * (int n + 1) - (?loss n + int (five_wake_trim (n mod 6)))"
          by (simp add: algebra_simps)
        finally show ?thesis .
      qed
    qed
  qed
  note total = five_wake_six_pair_crop
  have bounds: "?W 0 - 4 \<le> ?W 6 \<and> ?W 6 \<le> ?W 0 + 8"
    using prefix[of 6, OF order_refl] by (simp only: total; simp add: algebra_simps)
  have room: "length (five_wake_edge 0) + clearance < length w"
    using source high by (cases suffix) simp_all
  show "int (length w) - 4 \<le> ?W 6" using bounds by simp
  show "?W 6 \<le> int (length w) + 8" using bounds by simp
  show "int (length (five_wake_edge 0) + clearance) - 4 < ?W 6"
    using bounds room by (simp only: funpow_0 id_apply; linarith)
qed

ML \<open>
  val checked = @{thms five_wake_scan_append five_wake_scan_length five_wake_block five_wake_clear
    five_wake_blocks five_wake_conjugate five_wake_blocks_clear five_wake_phase_cases five_wake_edge_scan
    five_wake_edge_end five_wake_edge_trim five_wake_finite_scan
    five_wake_scan_digit five_wake_scan_fringe five_wake_finite_physical
    five_wake_issued_border_trim five_wake_prefix_from_fringe five_wake_issued_step
    five_wake_issued_horizon
    five_wake_border_image five_wake_physical_ordered_faces
    five_wake_clear_effect_admitted five_wake_clear_prefix_minimum five_wake_clear_guard_iff
    five_wake_clear_admitted_prefix five_wake_source_admitted_faces
    five_wake_six_pair_width_noncontact};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted ordered wake";
\<close>
end
