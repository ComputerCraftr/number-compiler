theory Double_Reverse_Ordered_Rotor_Source
  imports Double_Reverse_Ordered_Temporal_Seams.Double_Reverse_Ordered_Temporal_Seams
begin

text \<open>The two-cell five-reverse rotor is an interior response, not a
certificate for either physical fringe. Source agreement is required over
each complete causal interval before applying it to an issued source.\<close>

text \<open>Four updates with the physical zero inlet erase an admitted
base-100 cell. This is a finite cell law; it does not identify native code
or assert future source admission.\<close>

lemma reflected_H_zero_inlet_four:
  assumes factor: "m = 2 \<or> m = 5" and cell: "c < 100"
  shows "reflected_H_cell m 0 (reflected_H_cell m 0
    (reflected_H_cell m 0 (reflected_H_cell m 0 c))) = 0"
proof -
  let ?F = "reflected_H_cell m 0"
  let ?q = "10 div m"
  let ?D = "\<lambda>x::nat. (m * (x mod ?q)) div ?q"
  have short: "?D x < 10 \<and> ?D (?D x) = 0" for x
  proof -
    have r: "x mod ?q < ?q" by (rule mod_less_divisor) (use factor in auto)
    have bound: "(k * y) div (10 div k) < 10 \<and>
        (k * (((k * y) div (10 div k)) mod (10 div k))) div (10 div k) = 0"
      if "k=2 \<or> k=5" "y < 10 div k" for y k :: nat
    proof (cases "k = 2")
      case True
      have y: "y < 5" using that(2) True by simp
      have small: "(2*y) div 5 < 2" using y by arith
      have reduced: "((2*y) div 5) mod 5 = (2*y) div 5" by (rule mod_less) (use small in arith)
      have zero: "(2 * ((2*y) div 5)) div 5 = 0" using small by arith
      have le: "(2*y) div 5 < 10" using small by arith
      show ?thesis by (simp add: True le reduced zero)
    next
      case False
      have five: "k = 5" using that(1) False by simp
      have "y < 2" using that(2) five by simp
      then have "y = 0 \<or> y = 1" by arith
      then show ?thesis using five by auto
    qed
    show ?thesis by (rule bound[OF factor r])
  qed
  have low: "?F x mod 10 = ?D (x mod 10)" for x
  proof -
    have reduced: "?D (x mod 10) mod 10 = ?D (x mod 10)"
      by (rule mod_less[OF conjunct1[OF short]])
    show ?thesis
      by (simp add: reflected_H_cell_def reflected_H_pair_def reflected_H_pair_parts_def
          Let_def reduced add.assoc[symmetric])
  qed
  have high: "?F (10 * y) = 10 * ?D y" for y
    by (simp add: reflected_H_cell_def reflected_H_pair_def reflected_H_pair_parts_def Let_def)
  have cleared: "?F (?F c) mod 10 = 0" by (simp only: low conjunct2[OF short])
  have split: "?F (?F c) = 10 * (?F (?F c) div 10)"
    using div_mult_mod_eq[of "?F (?F c)" 10] cleared by (simp add: mult.commute)
  show ?thesis
    by (subst split) (simp only: high conjunct2[OF short] mult_zero_right)
qed

lemma reflected_H_zero_inlet_zero:
  assumes "m = 2 \<or> m = 5"
  shows "reflected_H_cell m 0 0 = 0"
  using assms by (auto simp: reflected_H_cell_def reflected_H_pair_def
      reflected_H_pair_parts_def Let_def)

lemma reflected_H_cell_base100:
  assumes "m = 2 \<or> m = 5" "previous < 100" "current < 100"
  shows "reflected_H_cell m previous current < 100"
proof -
  let ?q = "10 div m"
  have digit: "m * (a mod ?q) + b div ?q < 10" if "b < 10" for a b :: nat
  proof -
    have combine: "k*r + d < 10" if "r < q" "d < k" "k*q = 10" for k r d q :: nat
    proof -
      have "k*r + d < k * Suc r" using that(2) by simp
      also have "... \<le> k*q" by (rule mult_left_mono) (use that(1) in simp_all)
      finally show ?thesis using that(3) by simp
    qed
    have rem: "a mod ?q < ?q" by (rule mod_less_divisor) (use assms(1) in auto)
    have carry: "b div ?q < m"
    proof (cases "m=2")
      case True then show ?thesis using that by (simp; arith)
    next
      case False
      then have "m=5" using assms(1) by simp
      then show ?thesis using that by (simp; arith)
    qed
    show ?thesis by (rule combine[OF rem carry]) (use assms(1) in auto)
  qed
  let ?before = "m * (previous div 10 mod ?q) + previous mod 10 div ?q"
  let ?first = "m * (current mod 10 mod ?q) + previous div 10 div ?q"
  let ?second = "m * (current div 10 mod ?q) + current mod 10 div ?q"
  have first: "?first < 10" by (rule digit) (use assms(2) in arith)
  have second: "?second < 10" by (rule digit) simp
  have low: "m * (?before mod ?q) + ?first div ?q < 10" by (rule digit[OF first])
  have high: "m * (?first mod ?q) + ?second div ?q < 10" by (rule digit[OF second])
  have pack: "(b+a) + 10*(d+c) < 100" if "a+b < 10" "c+d < 10"
    for a b c d :: nat using that by arith
  show ?thesis
    unfolding reflected_H_cell_def reflected_H_pair_def reflected_H_pair_parts_def
      Let_def fst_conv snd_conv
    by (rule pack[OF low high])
qed

text \<open>The trajectory stores only the cells left of a moving frontier.
The new frontier cell is an admitted source cell; the zero outside the low
end is supplied by the physical inlet, never by an uninitialized array slot.\<close>

theorem reflected_zero_inlet_causal_prefix:
  fixes cells :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes factor: "m = 2 \<or> m = 5" and width: "0 < width"
    and initial: "\<And>j. j < width \<Longrightarrow> cells 0 j < 100"
    and frontier: "\<And>t. cells (Suc t) (width+t) < 100"
    and step: "\<And>t j. j < width+t \<Longrightarrow>
      cells (Suc t) j = reflected_H_cell m
        (if j = 0 then 0 else cells t (j-1)) (cells t j)"
    and elapsed: "4 * (Suc j) \<le> t"
  shows "cells t j = 0"
proof -
  have bounded: "\<And>j. j < width+t \<Longrightarrow> cells t j < 100" for t
  proof (induction t)
    case 0
    then show ?case using initial by simp
  next
    case (Suc t)
    fix j assume in_range: "j < width + Suc t"
    show "cells (Suc t) j < 100"
    proof (cases "j < width+t")
      case True
      have current: "cells t j < 100" by (rule Suc.IH[OF True])
      have previous: "(if j = 0 then 0 else cells t (j-1)) < 100"
      proof (cases "j=0")
        case True then show ?thesis by simp
      next
        case False
        have "j-1 < width+t" using True by simp
        then show ?thesis using Suc.IH False by simp
      qed
      show ?thesis unfolding step[OF True]
        by (rule reflected_H_cell_base100[OF factor previous current])
    next
      case False
      have "j = width+t" using in_range False by simp
      then show ?thesis using frontier[of t] by simp
    qed
  qed
  have cleared: "\<And>t. 4 * Suc j \<le> t \<Longrightarrow> cells t j = 0" for j
  proof (induction j)
    case 0
    fix t assume enough: "4 * Suc 0 \<le> t"
    let ?u = "t - 4"
    have final: "t = Suc (Suc (Suc (Suc ?u)))" using enough by arith
    have start: "cells ?u 0 < 100" by (rule bounded) (use width in simp)
    have transitions: "cells (Suc v) 0 = reflected_H_cell m 0 (cells v 0)" for v
      using step[where t=v and j=0] width by simp
    show "cells t 0 = 0"
      by (subst final, simp only: transitions reflected_H_zero_inlet_four[OF factor start])
  next
    case (Suc j)
    fix t assume enough: "4 * Suc (Suc j) \<le> t"
    let ?u = "t - 4"
    have final: "t = Suc (Suc (Suc (Suc ?u)))" using enough by arith
    have ready: "4 * Suc j \<le> ?u" using enough by arith
    have start: "cells ?u (Suc j) < 100" by (rule bounded) (use ready width in arith)
    have transition: "cells (Suc v) (Suc j) = reflected_H_cell m 0 (cells v (Suc j))"
      if "?u \<le> v" for v
    proof -
      have inside: "Suc j < width+v" using width ready that by arith
      have zero: "cells v j = 0" by (rule Suc.IH) (use ready that in arith)
      show ?thesis using step[where t=v and j="Suc j", OF inside] zero by simp
    qed
    show "cells t (Suc j) = 0"
      by (subst final, simp add: transition reflected_H_zero_inlet_four[OF factor start])
  qed
  show ?thesis by (rule cleared[OF elapsed])
qed

definition reflected_five_rotor :: "int \<Rightarrow> nat" where
  "reflected_five_rotor position = (if even position then 15 else 84)"

lemma reflected_five_rotor_step:
  "reflected_H_cell 5 (reflected_five_rotor (position - 1))
      (reflected_five_rotor position) = reflected_five_rotor (position + 1)"
  by (cases "even position")
    (simp_all add: reflected_five_rotor_def reflected_H_cell_def
      reflected_H_pair_def reflected_H_pair_parts_def Let_def)

lemma reflected_five_rotor_nonidentity:
  "reflected_five_rotor 0 \<noteq> reflected_five_rotor 1"
  by (simp add: reflected_five_rotor_def)

lemma reflected_rotating_inlet_iter:
  assumes step: "\<And>j. reflected_H_cell m (rotor (j-1)) (rotor j) = rotor (j+int rotation)"
  shows "reflected_cell_iter m t rotor j = rotor (j+int (rotation*t))"
proof (induction t arbitrary: j)
  case 0
  then show ?case by simp
next
  case (Suc t)
  have left: "j-1+int (rotation*t) = (j+int (rotation*t))-1" by simp
  have result: "j+int (rotation*t)+int rotation = j+int (rotation*Suc t)"
    by (simp only: mult_Suc_right of_nat_add; linarith)
  show ?case
    by (simp only: reflected_cell_iter.simps Suc.IH left step result)
qed

lemma reflected_five_rotor_iter:
  "reflected_cell_iter 5 ticks reflected_five_rotor position =
    reflected_five_rotor (position + int ticks)"
  using reflected_rotating_inlet_iter[where m=5 and rotor=reflected_five_rotor and rotation=1
      and t=ticks and j=position]
  by (simp add: reflected_five_rotor_step)

lemma reflected_cell_iter_interval_cong:
  fixes position :: int
  assumes agreement: "\<And>j. position - int ticks \<le> j \<Longrightarrow> j \<le> position \<Longrightarrow>
      source j = other j"
  shows "reflected_cell_iter multiplier ticks source position =
    reflected_cell_iter multiplier ticks other position"
  using agreement
proof (induction ticks arbitrary: position)
  case 0
  then show ?case by simp
next
  case (Suc ticks)
  have left: "reflected_cell_iter multiplier ticks source (position - 1) =
      reflected_cell_iter multiplier ticks other (position - 1)"
  proof (rule Suc.IH)
    fix j :: int
    assume low: "position - 1 - int ticks \<le> j" and high: "j \<le> position - 1"
    have lower: "position - int (Suc ticks) \<le> j"
      using low by (simp only: of_nat_Suc; linarith)
    have upper: "j \<le> position" using high by linarith
    show "source j = other j" by (rule Suc.prems[OF lower upper])
  qed
  have right: "reflected_cell_iter multiplier ticks source position =
      reflected_cell_iter multiplier ticks other position"
  proof (rule Suc.IH)
    fix j :: int
    assume low: "position - int ticks \<le> j" and high: "j \<le> position"
    have lower: "position - int (Suc ticks) \<le> j"
      using low by (simp only: of_nat_Suc; linarith)
    show "source j = other j" by (rule Suc.prems[OF lower high])
  qed
  show ?case by (simp only: reflected_cell_iter.simps left right)
qed

theorem reflected_five_rotor_source_faces:
  fixes left right :: "nat \<Rightarrow> int"
  assumes left_halo: "\<And>j. left ticks - int ticks \<le> j \<Longrightarrow> j \<le> left ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
    and right_halo: "\<And>j. right ticks - int ticks \<le> j \<Longrightarrow> j \<le> right ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
  shows "reflected_temporal_faces 5 (reflected_cell_at (double_reverse_source_slp_word source))
      phase left right ticks =
    ((phase + ticks) mod 2, reflected_five_rotor (left ticks + int ticks),
      reflected_five_rotor (right ticks + int ticks))"
  using reflected_cell_iter_interval_cong[OF left_halo]
    reflected_cell_iter_interval_cong[OF right_halo]
  by (simp only: reflected_temporal_faces_def reflected_five_rotor_iter)

theorem reflected_five_rotor_source_faces_join:
  fixes left right :: "nat \<Rightarrow> int"
  assumes left_halo: "\<And>j. left ticks - int ticks \<le> j \<Longrightarrow> j \<le> left ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
    and right_halo: "\<And>j. right ticks - int ticks \<le> j \<Longrightarrow> j \<le> right ticks \<Longrightarrow>
      reflected_cell_at (double_reverse_source_slp_word source) j = reflected_five_rotor j"
  shows "reflected_temporal_join split
      (reflected_temporal_faces 5 (reflected_cell_at (double_reverse_source_slp_word source))
        phase left right)
      (reflected_temporal_faces 5
        (reflected_cell_iter 5 split (reflected_cell_at (double_reverse_source_slp_word source)))
        ((phase + split) mod 2) (\<lambda>t. left (split + t)) (\<lambda>t. right (split + t))) ticks =
    ((phase + ticks) mod 2, reflected_five_rotor (left ticks + int ticks),
      reflected_five_rotor (right ticks + int ticks))"
  by (simp only: reflected_temporal_faces_join
      reflected_five_rotor_source_faces[OF left_halo right_halo])

text \<open>The source halo hypotheses remain explicit. The cyclic interior
does not supply an exterior temporal stream, a physical crop, or a work bound
for the native fringe sweep.\<close>

text \<open>A source-checked cyclic response supplies these moving cone
frontiers. The cyclic equation below is the mathematical obligation of the
finite native word check; it does not itself authenticate the input bytes or
identify an in-place implementation with this iterator.\<close>

definition reflected_periodic_word :: "nat list \<Rightarrow> int \<Rightarrow> nat" where
  "reflected_periodic_word word j = word ! nat (j mod int (length word))"

lemma reflected_periodic_word_checked_step:
  assumes nonempty: "word \<noteq> []"
    and checked: "\<And>i. 0 \<le> i \<Longrightarrow> i < int (length word) \<Longrightarrow>
      reflected_H_cell m (word ! nat ((i-1) mod int (length word)))
        (word ! nat i) = word ! nat ((i+int rotation) mod int (length word))"
  shows "reflected_H_cell m (reflected_periodic_word word (j-1))
      (reflected_periodic_word word j) = reflected_periodic_word word (j+int rotation)"
proof -
  let ?p = "int (length word)"
  let ?i = "j mod ?p"
  have positive: "0 < ?p" using nonempty by simp
  have lower: "0 \<le> ?i" and upper: "?i < ?p" using positive by simp_all
  have previous: "(?i-1) mod ?p = (j-1) mod ?p"
    by (simp only: mod_diff_left_eq)
  have following: "(?i+int rotation) mod ?p = (j+int rotation) mod ?p"
    by (simp only: mod_add_left_eq)
  show ?thesis using checked[OF lower upper] previous following
    by (simp only: reflected_periodic_word_def)
qed

theorem reflected_rotor_checked_frontiers:
  fixes offset :: int
  assumes step: "\<And>j. reflected_H_cell m (rotor (j-1)) (rotor j) = rotor (j+int rotation)"
    and time: "t < span"
    and left: "\<And>j. offset \<le> j \<Longrightarrow> j < offset+int span \<Longrightarrow>
      left_source j = rotor (j-offset)"
    and right: "\<And>j. 0 \<le> j \<Longrightarrow> j < int span \<Longrightarrow>
      right_source j = rotor (j+int right_phase)"
  shows "reflected_cell_iter m t left_source (offset+int t) =
      rotor (int t+int (rotation*t))"
    and "reflected_cell_iter m t right_source (int span-1) =
      rotor (int span-1+int right_phase+int (rotation*t))"
proof -
  have left_eq: "reflected_cell_iter m t left_source (offset+int t) =
      reflected_cell_iter m t (\<lambda>j. rotor (j-offset)) (offset+int t)"
  proof (rule reflected_cell_iter_interval_cong)
    fix j :: int
    assume "offset+int t-int t \<le> j" "j \<le> offset+int t"
    then have "offset \<le> j" "j < offset+int span" using time by linarith+
    then show "left_source j = rotor (j-offset)" by (rule left)
  qed
  have right_eq: "reflected_cell_iter m t right_source (int span-1) =
      reflected_cell_iter m t (\<lambda>j. rotor (j+int right_phase)) (int span-1)"
  proof (rule reflected_cell_iter_interval_cong)
    fix j :: int
    assume "int span-1-int t \<le> j" "j \<le> int span-1"
    then have "0 \<le> j" "j < int span" using time by linarith+
    then show "right_source j = rotor (j+int right_phase)" by (rule right)
  qed
  have left_step: "reflected_H_cell m ((\<lambda>j. rotor (j-offset)) (j-1))
      ((\<lambda>j. rotor (j-offset)) j) = (\<lambda>j. rotor (j-offset)) (j+int rotation)" for j
    using step[of "j-offset"] by (simp add: algebra_simps)
  have right_step: "reflected_H_cell m ((\<lambda>j. rotor (j+int right_phase)) (j-1))
      ((\<lambda>j. rotor (j+int right_phase)) j) = (\<lambda>j. rotor (j+int right_phase)) (j+int rotation)" for j
    using step[of "j+int right_phase"] by (simp add: algebra_simps)
  show "reflected_cell_iter m t left_source (offset+int t) = rotor (int t+int (rotation*t))"
    using left_eq reflected_rotating_inlet_iter[where rotor="\<lambda>j. rotor (j-offset)"
      and rotation=rotation and t=t and j="offset+int t", OF left_step] by simp
  show "reflected_cell_iter m t right_source (int span-1) =
      rotor (int span-1+int right_phase+int (rotation*t))"
    using right_eq reflected_rotating_inlet_iter[where rotor="\<lambda>j. rotor (j+int right_phase)"
      and rotation=rotation and t=t and j="int span-1", OF right_step] by (simp add: ac_simps)
qed

text \<open>A finite sweep may retain only a growing exceptional cone. Its
inlet and fresh frontier must be supplied by the same physical source at
each time; the theorem does not infer those values from a projected cycle.\<close>

lemma reflected_growing_cone_exact:
  fixes lo hi :: int and span :: nat
  assumes bounds: "lo \<le> hi"
    and initial: "\<And>j. lo \<le> j \<Longrightarrow> j < hi \<Longrightarrow>
      region 0 j = source j"
    and inlet: "\<And>t. t < span \<Longrightarrow>
      region t (lo-1) = reflected_cell_iter m t source (lo-1)"
    and frontier: "\<And>t. t < span \<Longrightarrow>
      region t (hi+int t) = reflected_cell_iter m t source (hi+int t)"
    and action: "\<And>t j. t < span \<Longrightarrow> lo \<le> j \<Longrightarrow>
      j < hi+int (Suc t) \<Longrightarrow>
      region (Suc t) j = reflected_H_cell m (region t (j-1)) (region t j)"
  shows "t \<le> span \<Longrightarrow> lo \<le> j \<Longrightarrow> j < hi+int t \<Longrightarrow>
    region t j = reflected_cell_iter m t source j"
proof (induction t arbitrary: j)
  case 0
  then show ?case using initial[of j] by simp
next
  case (Suc t)
  have time: "t < span" using Suc.prems(1) by simp
  have upper: "j \<le> hi+int t" using Suc.prems(3) by (simp only: of_nat_Suc; linarith)
  have current: "region t j = reflected_cell_iter m t source j"
  proof (cases "j = hi+int t")
    case True
    then show ?thesis using frontier[OF time] by simp
  next
    case False
    have high: "j < hi+int t" using upper False by linarith
    show ?thesis by (rule Suc.IH[OF _ Suc.prems(2) high]) (use time in simp)
  qed
  have previous: "region t (j-1) = reflected_cell_iter m t source (j-1)"
  proof (cases "j = lo")
    case True
    then show ?thesis using inlet[OF time] by simp
  next
    case False
    have low: "lo \<le> j-1" and high: "j-1 < hi+int t"
      using Suc.prems(2) upper False by linarith+
    show ?thesis by (rule Suc.IH[OF _ low high]) (use time in simp)
  qed
  show ?case
    using action[OF time Suc.prems(2,3)] previous current
    by (simp only: reflected_cell_iter.simps)
qed

lemma reflected_high_zero_frontier:
  assumes high: "int (length cells) + int t \<le> j"
  shows "reflected_cell_iter m t (reflected_cell_at cells) j = 0"
  using high
proof (induction t arbitrary: j)
  case 0
  then show ?case by (simp add: reflected_cell_at_def)
next
  case (Suc t)
  have prev: "int (length cells) + int t \<le> j-1"
    and here: "int (length cells) + int t \<le> j"
    using Suc.prems by (simp only: of_nat_Suc; linarith)+
  show ?case
    by (simp add: Suc.IH[OF prev] Suc.IH[OF here] reflected_H_cell_def
        reflected_H_pair_def reflected_H_pair_parts_def Let_def)
qed

theorem reflected_growing_cone_crops:
  assumes left_initial: "\<And>j. 0 \<le> j \<Longrightarrow> j < int A \<Longrightarrow>
      left 0 j = reflected_cell_at cells j"
    and left_inlet: "\<And>t. t < span \<Longrightarrow> left t (-1) = 0"
    and left_frontier: "\<And>t. t < span \<Longrightarrow>
      left t (int A+int t) = reflected_cell_iter m t (reflected_cell_at cells) (int A+int t)"
    and left_step: "\<And>t j. t < span \<Longrightarrow> 0 \<le> j \<Longrightarrow>
      j < int A+int (Suc t) \<Longrightarrow>
      left (Suc t) j = reflected_H_cell m (left t (j-1)) (left t j)"
    and size: "length suffix = span+F"
    and right_initial: "\<And>j. int span \<le> j \<Longrightarrow> j < int (span+F) \<Longrightarrow>
      right 0 j = reflected_cell_at suffix j"
    and right_inlet: "\<And>t. t < span \<Longrightarrow>
      right t (int span-1) = reflected_cell_iter m t (reflected_cell_at suffix) (int span-1)"
    and right_frontier: "\<And>t. t < span \<Longrightarrow>
      right t (int (span+F)+int t) = 0"
    and right_step: "\<And>t j. t < span \<Longrightarrow> int span \<le> j \<Longrightarrow>
      j < int (span+F)+int (Suc t) \<Longrightarrow>
      right (Suc t) j = reflected_H_cell m (right t (j-1)) (right t j)"
  shows "map (left span \<circ> int) [0..<A+span] =
      map (reflected_cell_iter m span (reflected_cell_at cells) \<circ> int) [0..<A+span]"
    and "map (right span \<circ> int) [span..<span+F+span] =
      map (reflected_cell_iter m span (reflected_cell_at suffix) \<circ> int) [span..<span+F+span]"
proof -
  have zero_inlet: "left t (0-1) = reflected_cell_iter m t (reflected_cell_at cells) (0-1)"
    if "t < span" for t
    using left_inlet[OF that] reflected_cell_iter_zero_halo[where position="-1" and m=m and time=t and cells=cells] by simp
  have left_exact: "left span j = reflected_cell_iter m span (reflected_cell_at cells) j"
    if "0 \<le> j" "j < int A+int span" for j
    by (rule reflected_growing_cone_exact[where lo=0 and hi="int A" and span=span,
      OF _ left_initial zero_inlet left_frontier left_step _ that]) simp_all
  have high_zero: "right t (int (span+F)+int t) =
      reflected_cell_iter m t (reflected_cell_at suffix) (int (span+F)+int t)"
    if "t < span" for t
    using right_frontier[OF that] reflected_high_zero_frontier[where cells=suffix
      and t=t and j="int (span+F)+int t" and m=m] size by simp
  have right_exact: "right span j = reflected_cell_iter m span (reflected_cell_at suffix) j"
    if "int span \<le> j" "j < int (span+F)+int span" for j
    by (rule reflected_growing_cone_exact[where lo="int span" and hi="int (span+F)" and span=span,
      OF _ right_initial right_inlet high_zero right_step _ that]) simp_all
  show "map (left span \<circ> int) [0..<A+span] =
      map (reflected_cell_iter m span (reflected_cell_at cells) \<circ> int) [0..<A+span]"
    using left_exact by (intro map_cong) auto
  show "map (right span \<circ> int) [span..<span+F+span] =
      map (reflected_cell_iter m span (reflected_cell_at suffix) \<circ> int) [span..<span+F+span]"
    using right_exact by (intro map_cong) auto
qed

ML \<open>
  val checked = @{thms reflected_H_zero_inlet_four reflected_H_zero_inlet_zero reflected_H_cell_base100
    reflected_zero_inlet_causal_prefix
    reflected_five_rotor_step reflected_five_rotor_nonidentity
    reflected_five_rotor_iter reflected_cell_iter_interval_cong
    reflected_five_rotor_source_faces reflected_five_rotor_source_faces_join
    reflected_rotating_inlet_iter reflected_periodic_word_checked_step
    reflected_rotor_checked_frontiers reflected_growing_cone_exact
    reflected_high_zero_frontier reflected_growing_cone_crops};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Untrusted ordered rotor source proof";
\<close>

end
