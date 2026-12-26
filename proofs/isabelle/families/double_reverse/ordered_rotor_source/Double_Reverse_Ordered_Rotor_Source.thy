theory Double_Reverse_Ordered_Rotor_Source
  imports Double_Reverse_Ordered_Temporal_Seams.Double_Reverse_Ordered_Temporal_Seams
begin

text \<open>The two-cell five-reverse rotor is an interior response, not a
certificate for either physical fringe. Source agreement is required over
each complete causal interval before applying it to an issued source.\<close>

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
  val checked = @{thms reflected_five_rotor_step reflected_five_rotor_nonidentity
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
