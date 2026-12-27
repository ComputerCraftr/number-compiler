theory Five_Reverse_Wake_Grammar_Halo
  imports Five_Reverse_Wake_Ordered_Width_Transport
begin

text \<open>The source grammar has the same zero exterior as the physical
face. Its normalized step computes the existing ordered stencil and resets
only the negative exterior. A finite source prefix is its authority.\<close>

definition five_wake_grammar_step :: "(int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "five_wake_grammar_step G j = (if j < 0 then 0 else five_high_face_step G j)"

lemma five_wake_grammar_negative:
  assumes "\<And>x. x < 0 \<Longrightarrow> G x = 0" and "j < 0"
  shows "(five_wake_grammar_step ^^ n) G j = 0"
  using assms
  by (induction n) (simp_all add: five_wake_grammar_step_def funpow.simps comp_apply)

text \<open>Each pair requires exactly two additional high cells. This is
an agreement theorem for a physically issued source, not an assertion of
an infinite physical source or a grammar return.\<close>

theorem five_wake_grammar_tight_cone:
  fixes w suffix :: "nat list" and k T n m :: nat and j :: int
    and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and time: "n \<le> T" and size: "2 \<le> m"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (m+2*n) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and low: "0 \<le> j" and high: "j < int m"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) j =
    (five_wake_grammar_step ^^ n) G j"
  using time size initial low high
proof (induction n arbitrary: m j)
  case 0
  have eq: "five_high_physical_face w j = G j"
    by (rule "0.prems"(3)) (use "0.prems"(4,5) in simp_all)
  show ?case using eq by simp
next
  case (Suc n)
  have before: "n \<le> T" and after: "Suc n \<le> T" using Suc.prems(1) by arith+
  have larger: "2 \<le> m+2" using Suc.prems(2) by arith
  have window: "five_high_physical_face ((five_point_two_word ^^ n) w) x =
      (five_wake_grammar_step ^^ n) G x"
    if "-2 \<le> x" "x \<le> int m+1" for x :: int
  proof (cases "x < 0")
    case True
    have zero: "(five_wake_grammar_step ^^ n) G x = 0"
      by (rule five_wake_grammar_negative[OF exterior True])
    show ?thesis using True zero
      by (simp add: five_high_physical_face_def fringe_cell_def)
  next
    case False
    have nonnegative: "0 \<le> x" using False by arith
    have fit: "x < int (m+2)" using that(2) by simp
    have initial': "five_high_physical_face w y = G y"
      if "0 \<le> y" "y < int ((m+2)+2*n)" for y :: int
    proof -
      have limit: "y < int (m+2*Suc n)"
        using that(2) by (simp add: algebra_simps)
      show ?thesis by (rule Suc.prems(3)[OF that(1) limit])
    qed
    show ?thesis by (rule Suc.IH[OF before larger initial' nonnegative fit])
  qed
  have step: "five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
  proof (rule five_high_ordered_demand_congruence(2)
      [where H="five_high_physical_face ((five_point_two_word ^^ n) w)"
        and K="(five_wake_grammar_step ^^ n) G" and m=m and j=j])
    show "2 \<le> m" by (rule Suc.prems(2))
  next
    fix x assume "-2 \<le> x" "x \<le> int m+1"
    show "five_high_physical_face ((five_point_two_word ^^ n) w) x =
        (five_wake_grammar_step ^^ n) G x" by (rule window[OF \<open>-2 \<le> x\<close> \<open>x \<le> int m+1\<close>])
  next
    show "0 \<le> j" by (rule Suc.prems(4))
    show "j < int m" by (rule Suc.prems(5))
  qed
  note current = five_wake_composite_source_faces(1)[OF dec canonical source before]
  note following = five_wake_composite_source_faces(1)[OF dec canonical source after]
  have physical_next: "five_high_physical_face ((five_point_two_word ^^ Suc n) w) j =
      five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) j"
    using current following by (simp only: funpow.simps comp_apply)
  have outer: "five_wake_grammar_step ((five_wake_grammar_step ^^ n) G) j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
    using Suc.prems(4) by (simp only: five_wake_grammar_step_def; simp)
  have grammar_next: "(five_wake_grammar_step ^^ Suc n) G j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
    using outer by (simp only: funpow.simps comp_apply)
  show ?case using physical_next step grammar_next by simp
qed

text \<open>A checked six-pair grammar return transfers the exact runtime
input aperture to the finite physical head comparison. The grammar return
and source-prefix identity are explicit checker obligations; this theorem
makes no claim that the Python grammar implementation has been refined.\<close>

theorem five_wake_grammar_six_pair_head:
  fixes w suffix :: "nat list" and k T :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (2*T+16) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
  shows "take (4+2*T) (rev w) =
    take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
proof -
  let ?m = "4+2*T"
  have six: "6 \<le> 6+T" by simp
  have size: "2 \<le> ?m" by simp
  have input: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int (?m+2*6)" for x :: int
    using initial[OF that(1)] that(2) by simp
  have face: "five_high_physical_face ((five_point_two_word ^^ 6) w) x =
      five_high_physical_face w x"
    if nonnegative: "0 \<le> x" and bound: "x < int ?m" for x :: int
  proof -
    note cone = five_wake_grammar_tight_cone
      [where w=w and suffix=suffix and k=k and T="6+T" and n=6 and m="?m" and j=x and G=G,
        OF dec canonical source exterior six size input nonnegative bound]
    have initial_bound: "x < int (2*T+16)" using bound by simp
    show ?thesis using cone initial[OF nonnegative initial_bound] returns by simp
  qed
  show ?thesis
  proof (rule nth_equalityI)
    show "length (take ?m (rev w)) = length (take ?m (rev ((five_point_two_word ^^ 6) w)))"
      using wwidth vwidth by simp
    fix i assume index: "i < length (take ?m (rev w))"
    have bound: "i < ?m" using index by simp
    have wi: "i < length w" and vi: "i < length ((five_point_two_word ^^ 6) w)"
      using bound wwidth vwidth by arith+
    have cell_eq: "five_high_physical_face ((five_point_two_word ^^ 6) w) (int i) =
        five_high_physical_face w (int i)"
      by (rule face) (use bound in simp_all)
    show "take ?m (rev w) ! i = take ?m (rev ((five_point_two_word ^^ 6) w)) ! i"
      using cell_eq wi vi bound
      by (simp add: five_high_physical_face_def fringe_cell_nat reflected_padded_source_def)
  qed
qed

text \<open>The grammar's periodic tail remains periodic after the ordered
step. The new boundary is the same trim-dependent boundary used by the
finite issuer; neither the periodicity nor the boundary claims physical
cells beyond the checked source aperture.\<close>

definition five_wake_grammar_boundary :: "nat \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> nat" where
  "five_wake_grammar_boundary b G = nat (max 0 (int b + 2 - int (five_high_face_trim G)))"

lemma five_wake_grammar_period_step:
  fixes b p :: nat and G :: "int \<Rightarrow> nat"
  assumes periodic: "\<And>x. int b \<le> x \<Longrightarrow> G (x+int p) = G x"
    and at: "int (five_wake_grammar_boundary b G) \<le> j"
  shows "five_wake_grammar_step G (j+int p) = five_wake_grammar_step G j"
proof -
  let ?u = "int (five_high_face_trim G)"
  have nonnegative: "0 \<le> j"
    using at by simp
  have norm: "int (five_wake_grammar_boundary b G) = max 0 (int b + 2 - ?u)"
    by (simp add: five_wake_grammar_boundary_def)
  have boundary: "int b + 2 - ?u \<le> j"
    using at norm by linarith
  have e0: "G (j+?u+int p) = G (j+?u)"
    by (rule periodic) (use boundary in linarith)
  have e1: "G (j+?u-1+int p) = G (j+?u-1)"
    by (rule periodic) (use boundary in linarith)
  have e2: "G (j+?u-2+int p) = G (j+?u-2)"
    by (rule periodic) (use boundary in linarith)
  have shift0: "j+int p+?u = j+?u+int p" by linarith
  have shift1: "j+?u+int p-1 = j+?u-1+int p" by linarith
  have shift2: "j+?u+int p-2 = j+?u-2+int p" by linarith
  show ?thesis using nonnegative
    by (simp only: five_wake_grammar_step_def five_high_face_step_def Let_def
      shift0 shift1 shift2 e0 e1 e2; simp)
qed

fun five_wake_grammar_frontier :: "(int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "five_wake_grammar_frontier G b 0 = b"
| "five_wake_grammar_frontier G b (Suc n) =
    five_wake_grammar_boundary (five_wake_grammar_frontier G b n)
      ((five_wake_grammar_step ^^ n) G)"

lemma five_wake_grammar_period_iterate:
  fixes b p :: nat and G :: "int \<Rightarrow> nat"
  assumes periodic: "\<And>x. int b \<le> x \<Longrightarrow> G (x+int p) = G x"
    and at: "int (five_wake_grammar_frontier G b n) \<le> j"
  shows "(five_wake_grammar_step ^^ n) G (j+int p) =
    (five_wake_grammar_step ^^ n) G j"
  using at
proof (induction n arbitrary: j)
  case 0
  have base: "int b \<le> j" using 0 by simp
  show ?case using periodic[OF base] by simp
next
  case (Suc n)
  have prior: "(five_wake_grammar_step ^^ n) G (x+int p) =
      (five_wake_grammar_step ^^ n) G x"
    if "int (five_wake_grammar_frontier G b n) \<le> x" for x
    by (rule Suc.IH[OF that])
  have bound: "int (five_wake_grammar_boundary (five_wake_grammar_frontier G b n)
      ((five_wake_grammar_step ^^ n) G)) \<le> j"
    using Suc.prems by (simp only: five_wake_grammar_frontier.simps)
  note next_step = five_wake_grammar_period_step
    [where G="(five_wake_grammar_step ^^ n) G"
      and b="five_wake_grammar_frontier G b n" and p=p and j=j, OF prior bound]
  show ?case using next_step by (simp only: funpow.simps comp_apply)
qed

text \<open>For two streams sharing a positive tail period, equality on the
finite boundary plus one complete period is extensional equality on their
nonnegative domain.\<close>

lemma five_wake_periodic_checked_prefix:
  fixes F G :: "int \<Rightarrow> nat" and b p :: nat
  assumes positive: "0 < p"
    and fp: "\<And>x. int b \<le> x \<Longrightarrow> F (x+int p) = F x"
    and gp: "\<And>x. int b \<le> x \<Longrightarrow> G (x+int p) = G x"
    and checked: "\<And>i. i < b+p \<Longrightarrow> F (int i) = G (int i)"
  shows "F (int i) = G (int i)"
proof (induction i rule: less_induct)
  case (less i)
  show ?case
  proof (cases "i < b+p")
    case True then show ?thesis by (rule checked)
  next
    case False
    have after: "b \<le> i-p" using False by arith
    have smaller: "i-p < i" using False positive by arith
    have index: "i-p+p = i" using False by arith
    have f: "F (int (i-p) + int p) = F (int (i-p))"
      by (rule fp) (use after in simp)
    have g: "G (int (i-p) + int p) = G (int (i-p))"
      by (rule gp) (use after in simp)
    note ih = less.IH[OF smaller]
    show ?thesis using f g ih by (simp only: of_nat_add[symmetric] index)
  qed
qed

corollary five_wake_grammar_checked_return:
  fixes G :: "int \<Rightarrow> nat" and b p :: nat
  assumes positive: "0 < p"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and periodic: "\<And>x. int b \<le> x \<Longrightarrow> G (x+int p) = G x"
    and checked: "\<And>i. i < max b (five_wake_grammar_frontier G b 6)+p \<Longrightarrow>
      (five_wake_grammar_step ^^ 6) G (int i) = G (int i)"
  shows "(five_wake_grammar_step ^^ 6) G = G"
proof (rule ext)
  fix x :: int
  show "(five_wake_grammar_step ^^ 6) G x = G x"
  proof (cases "x < 0")
    case True
    show ?thesis using five_wake_grammar_negative[where n=6 and G=G, OF exterior True] exterior[OF True] by simp
  next
    case False
    let ?b = "max b (five_wake_grammar_frontier G b 6)"
    have nonnegative: "0 \<le> x" using False by arith
    have fp: "(five_wake_grammar_step ^^ 6) G (y+int p) =
        (five_wake_grammar_step ^^ 6) G y" if "int ?b \<le> y" for y
    proof -
      have at: "int (five_wake_grammar_frontier G b 6) \<le> y"
        using that by simp
      show ?thesis by (rule five_wake_grammar_period_iterate
        [where G=G and b=b and p=p and n=6 and j=y, OF periodic at])
    qed
    have gp: "G (y+int p) = G y" if "int ?b \<le> y" for y
      by (rule periodic) (use that in simp)
    note same = five_wake_periodic_checked_prefix
      [where F="(five_wake_grammar_step ^^ 6) G" and G=G and b="?b" and p=p and i="nat x",
        OF positive fp gp checked]
    show ?thesis using same nonnegative by simp
  qed
qed

lemma five_wake_grammar_source_prefix:
  fixes w :: "nat list" and G :: "int \<Rightarrow> nat" and N :: nat
  assumes width: "N \<le> length w"
    and prefix: "take N (rev w) = map (\<lambda>i. G (int i)) [0..<N]"
    and low: "0 \<le> x" and high: "x < int N"
  shows "five_high_physical_face w x = G x"
proof -
  let ?i = "nat x"
  have cast: "int ?i = x" using low by simp
  have bound: "?i < N" using high cast by linarith
  have physical: "?i < length w" using bound width by arith
  have digit: "rev w ! ?i = G (int ?i)"
    using arg_cong[OF prefix, where f="\<lambda>xs. xs ! ?i"] bound by simp
  have padded: "reflected_padded_source (rev w) ?i = G (int ?i)"
    using digit physical by (simp only: reflected_padded_source_def length_rev if_P)
  have cell: "five_high_physical_face w (int ?i) = G (int ?i)"
    using padded by (simp only: five_high_physical_face_def fringe_cell_nat)
  show ?thesis using cell cast by simp
qed

corollary five_wake_checked_periodic_source_head:
  fixes w suffix :: "nat list" and k T b p :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and width: "2*T+16 \<le> length w"
    and prefix: "take (2*T+16) (rev w) = map (\<lambda>i. G (int i)) [0..<2*T+16]"
    and positive: "0 < p"
    and periodic: "\<And>x. int b \<le> x \<Longrightarrow> G (x+int p) = G x"
    and checked: "\<And>i. i < max b (five_wake_grammar_frontier G b 6)+p \<Longrightarrow>
      (five_wake_grammar_step ^^ 6) G (int i) = G (int i)"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
  shows "take (4+2*T) (rev w) =
    take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
proof -
  have initial: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int (2*T+16)" for x
    by (rule five_wake_grammar_source_prefix
      [where w=w and G=G and N="2*T+16" and x=x, OF width prefix that])
  have returns: "(five_wake_grammar_step ^^ 6) G = G"
    by (rule five_wake_grammar_checked_return
      [where G=G and b=b and p=p, OF positive exterior periodic checked])
  have wwidth: "4+2*T \<le> length w" using width by arith
  show ?thesis
    by (rule five_wake_grammar_six_pair_head
      [where w=w and suffix=suffix and k=k and T=T and G=G,
        OF dec canonical source exterior initial returns wwidth vwidth])
qed

text \<open>Normalization and signed width are physical consequences of
the ordered grammar head, not an independent proposed endpoint. Each trim
is bound to the two actual high inlet cells before its contribution is
added to the physical width law.\<close>

theorem five_wake_grammar_physical_normalization:
  fixes w suffix :: "nat list" and k T n :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and time: "n \<le> T"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (2+2*n) \<Longrightarrow>
      five_high_physical_face w x = G x"
  shows "int (length ((five_point_two_word ^^ n) w)) =
      int (length w) + 2*int n - (\<Sum>i<n. int (five_wake_trim (i mod 6))) -
      (\<Sum>i<n. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
    "\<And>i. i < n \<Longrightarrow> five_high_face_trim
      (five_high_physical_face ((five_point_two_word ^^ i) w)) =
      five_high_face_trim ((five_wake_grammar_step ^^ i) G)"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  have trim: "five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ i) w)) =
      five_high_face_trim ((five_wake_grammar_step ^^ i) G)" if "i < n" for i :: nat
  proof -
    have earlier: "i \<le> T" using that time by arith
    have two: "2 \<le> (2::nat)" by simp
    have input: "five_high_physical_face w x = G x"
      if "0 \<le> x" "x < int (2+2*i)" for x :: int
    proof -
      have within: "x < int (2+2*n)" using that(2) \<open>i < n\<close>
        by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
      show ?thesis by (rule initial[OF that(1) within])
    qed
    have h0: "five_high_physical_face ((five_point_two_word ^^ i) w) 0 =
        (five_wake_grammar_step ^^ i) G 0"
      by (rule five_wake_grammar_tight_cone
        [where w=w and suffix=suffix and k=k and T=T and n=i and m=2 and j=0 and G=G,
          OF dec canonical source exterior earlier two input]) simp_all
    have h1: "five_high_physical_face ((five_point_two_word ^^ i) w) 1 =
        (five_wake_grammar_step ^^ i) G 1"
      by (rule five_wake_grammar_tight_cone
        [where w=w and suffix=suffix and k=k and T=T and n=i and m=2 and j=1 and G=G,
          OF dec canonical source exterior earlier two input]) simp_all
    show ?thesis by (simp only: five_high_face_trim_def h0 h1)
  qed
  have trim_sum: "five_high_trim_sum (five_high_physical_face w) n =
      (\<Sum>i<n. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
  proof (unfold five_high_trim_sum_def, rule sum.cong[OF refl])
    fix i assume "i \<in> {..<n}"
    have before: "i < n" using \<open>i \<in> {..<n}\<close> by simp
    note face = five_wake_composite_source_faces(1)[OF dec canonical source]
    have physical: "five_high_physical_face ((five_point_two_word ^^ i) w) =
        (five_high_face_step ^^ i) (five_high_physical_face w)"
      by (rule face) (use before time in arith)
    show "int (five_high_face_trim ((five_high_face_step ^^ i) (five_high_physical_face w))) =
        int (five_high_face_trim ((five_wake_grammar_step ^^ i) G))"
      using trim[OF before] physical by simp
  qed
  note width = five_wake_physical_accumulated_width[OF dec canonical source time]
  show "int (length ((five_point_two_word ^^ n) w)) =
      int (length w) + 2*int n - (\<Sum>i<n. int (five_wake_trim (i mod 6))) -
      (\<Sum>i<n. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
    using width by (simp only: trim_sum)
  show "five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ i) w)) =
      five_high_face_trim ((five_wake_grammar_step ^^ i) G)" if "i < n" for i
    by (rule trim[OF that])
  note issued = five_wake_composite_source_faces[OF dec canonical source time]
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail" by (rule issued(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule issued(3))
qed

corollary five_wake_grammar_six_pair_width:
  fixes w suffix :: "nat list" and k T :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (14::nat) \<Longrightarrow>
      five_high_physical_face w x = G x"
  shows "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
    (\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
proof -
  have six: "6 \<le> 6+T" by simp
  have input: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int (2+2*6)" for x :: int
    using initial[OF that(1)] that(2) by simp
  note width = five_wake_grammar_physical_normalization(1)
    [where w=w and suffix=suffix and k=k and T="6+T" and n=6 and G=G,
      OF dec canonical source exterior six input]
  note crop = five_wake_six_pair_crop
  show ?thesis using width by (simp only: crop; simp)
qed

text \<open>The anchored period test is a finite shifted-prefix check,
not an exact tiling assertion. The last copy may be partial. Its periodic
grammar extrapolation agrees with the actual source only in the inspected
prefix; its continuation is a grammar, not a physical exterior.\<close>

lemma five_wake_anchored_period_digit:
  fixes xs :: "nat list" and p i :: nat
  assumes positive: "0 < p"
    and shift: "\<And>j. j+p < length xs \<Longrightarrow> xs ! j = xs ! (j+p)"
    and within: "i < length xs"
  shows "xs ! i = xs ! (i mod p)"
  using within
proof (induction i rule: less_induct)
  case (less i)
  show ?case
  proof (cases "i < p")
    case True
    then show ?thesis by simp
  next
    case False
    have smaller: "i-p < i" using positive False by arith
    have index: "i-p+p = i" using False by arith
    have edge: "xs ! (i-p) = xs ! i"
      using shift[of "i-p"] less.prems by (simp only: index)
    have within': "i-p < length xs" using smaller less.prems by arith
    note prior = less.IH[OF smaller within']
    have residue: "(i-p) mod p = i mod p"
      using index by (metis mod_add_self2)
    show ?thesis using edge prior residue by simp
  qed
qed

lemma five_wake_anchored_grammar_source:
  fixes w xs :: "nat list" and a p N :: nat and G :: "int \<Rightarrow> nat"
  assumes width: "N \<le> length w"
    and source: "take N (rev w) = a # xs"
    and positive: "0 < p" and repeats: "2*p \<le> length xs"
    and shift: "\<And>j. j+p < length xs \<Longrightarrow> xs ! j = xs ! (j+p)"
    and head: "G 0 = a"
    and tail: "\<And>j. G (int (Suc j)) = xs ! (j mod p)"
  shows "take N (rev w) = map (\<lambda>i. G (int i)) [0..<N]"
    "\<And>x. 1 \<le> x \<Longrightarrow> G (x+int p) = G x"
proof -
  have length: "N = Suc (length xs)" using arg_cong[OF source, where f=length] width by simp
  show "take N (rev w) = map (\<lambda>i. G (int i)) [0..<N]"
  proof (rule nth_equalityI)
    show "length (take N (rev w)) = length (map (\<lambda>i. G (int i)) [0..<N])"
      using width by simp
    fix i assume within: "i < length (take N (rev w))"
    have bound: "i < N" using within width by simp
    show "take N (rev w) ! i = map (\<lambda>i. G (int i)) [0..<N] ! i"
    proof (cases i)
      case 0
      then show ?thesis using source head bound by simp
    next
      case (Suc j)
      have jbound: "j < length xs" using bound length Suc by arith
      note digit = five_wake_anchored_period_digit
        [where xs=xs and p=p and i=j, OF positive shift jbound]
      show ?thesis using source digit tail[of j] bound Suc by simp
    qed
  qed
  show "G (x+int p) = G x" if "1 \<le> x" for x :: int
  proof -
    let ?j = "nat (x-1)"
    have nonnegative: "0 \<le> x-1" using that by arith
    have cast: "int ?j = x-1" using nonnegative by simp
    have x: "x = int (Suc ?j)" using cast by simp
    have shift_left: "x + int p = int (Suc ?j) + int p"
      by (rule arg_cong[OF x, where f="\<lambda>z::int. z+int p"])
    have shift_right: "int (Suc ?j) + int p = int (Suc (?j+p))"
      by (simp only: of_nat_Suc of_nat_add; linarith)
    have shifted: "x + int p = int (Suc (?j+p))"
      by (rule trans[OF shift_left shift_right])
    have shifted_value: "G (x+int p) = xs ! ((?j+p) mod p)"
      by (rule trans[OF arg_cong[OF shifted, where f=G] tail[of "?j+p"]])
    have digit_eq: "G x = xs ! (?j mod p)"
      by (rule trans[OF arg_cong[OF x, where f=G] tail[of ?j]])
    show ?thesis using shifted_value digit_eq by (simp only: mod_add_self2)
  qed
qed

corollary five_wake_anchored_checked_source_head:
  fixes w suffix xs :: "nat list" and a k T p :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and width: "2*T+16 \<le> length w"
    and actual: "take (2*T+16) (rev w) = a # xs"
    and positive: "0 < p" and repeats: "2*p \<le> length xs"
    and shift: "\<And>j. j+p < length xs \<Longrightarrow> xs ! j = xs ! (j+p)"
    and head: "G 0 = a" and tail: "\<And>j. G (int (Suc j)) = xs ! (j mod p)"
    and checked: "\<And>i. i < max 1 (five_wake_grammar_frontier G 1 6)+p \<Longrightarrow>
      (five_wake_grammar_step ^^ 6) G (int i) = G (int i)"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
  shows "take (4+2*T) (rev w) =
    take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
proof -
  note anchored = five_wake_anchored_grammar_source
    [where w=w and N="2*T+16" and a=a and xs=xs and p=p and G=G,
      OF width actual positive repeats shift head tail]
  have periodic: "G (x+int p) = G x" if "int (1::nat) \<le> x" for x :: int
  proof -
    have at_least_one: "(1::int) \<le> x" using that by simp
    show ?thesis by (rule anchored(2); (assumption | rule at_least_one))
  qed
  show ?thesis by (rule five_wake_checked_periodic_source_head
    [where w=w and suffix=suffix and k=k and T=T and b=1 and p=p and G=G,
      OF dec canonical source exterior width anchored(1) positive periodic checked vwidth]; assumption)
qed

text \<open>The authenticated input aperture is already sufficient for
the emitted physical head. Each of the six normalized high trims is at
most two, so the source-width guard implies the emitted-width guard rather
than requiring an independently asserted endpoint.\<close>

corollary five_wake_anchored_physical_return_guard:
  fixes w suffix xs :: "nat list" and a k T p :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and width: "2*T+16 \<le> length w"
    and actual: "take (2*T+16) (rev w) = a # xs"
    and positive: "0 < p" and repeats: "2*p \<le> length xs"
    and shift: "\<And>j. j+p < length xs \<Longrightarrow> xs ! j = xs ! (j+p)"
    and head: "G 0 = a" and tail: "\<And>j. G (int (Suc j)) = xs ! (j mod p)"
    and checked: "\<And>i. i < max 1 (five_wake_grammar_frontier G 1 6)+p \<Longrightarrow>
      (five_wake_grammar_step ^^ 6) G (int i) = G (int i)"
  shows "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
    "take (4+2*T) (rev w) = take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
    "\<exists>rest. (five_point_two_word ^^ 6) w = five_wake_issued 0 (Suc k) T @ rest"
proof -
  note anchored = five_wake_anchored_grammar_source
    [where w=w and N="2*T+16" and a=a and xs=xs and p=p and G=G,
      OF width actual positive repeats shift head tail]
  have initial: "five_high_physical_face w x = G x"
    if low: "0 \<le> x" and high: "x < int (14::nat)" for x :: int
  proof -
    have within: "x < int (2*T+16)" using high by simp
    show ?thesis by (rule five_wake_grammar_source_prefix
      [where w=w and G=G and N="2*T+16" and x=x, OF width anchored(1) low within]; assumption)
  qed
  note physical_width = five_wake_grammar_six_pair_width
    [where w=w and suffix=suffix and k=k and T=T and G=G,
      OF dec canonical source exterior initial]
  have one: "int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)) \<le> 2" for i
    by (simp add: five_high_face_trim_def five_point_trim_def)
  have total: "(\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G))) \<le> 12"
  proof -
    have "(\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G))) \<le>
        (\<Sum>i<(6::nat). (2::int))" by (rule sum_mono) (rule one)
    then show ?thesis by simp
  qed
  have vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
  proof -
    have cast: "int (4+2*T) \<le> int (length ((five_point_two_word ^^ 6) w))"
      using width physical_width total by (simp only: of_nat_add of_nat_mult of_nat_numeral; linarith)
    show ?thesis using cast by simp
  qed
  show "4+2*T \<le> length ((five_point_two_word ^^ 6) w)" by (rule vwidth)
  show "int (length ((five_point_two_word ^^ 6) w)) = int (length w) + 12 - 4 -
      (\<Sum>i<6. int (five_high_face_trim ((five_wake_grammar_step ^^ i) G)))"
    by (rule physical_width)
  show "take (4+2*T) (rev w) = take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
    by (rule five_wake_anchored_checked_source_head
      [where w=w and suffix=suffix and k=k and T=T and xs=xs and a=a and p=p and G=G,
        OF dec canonical source exterior width actual positive repeats shift head tail checked vwidth]; assumption)
  have six: "6 \<le> 6+T" by simp
  note issued = five_wake_composite_source_faces(2)[OF dec canonical source six]
  show "\<exists>rest. (five_point_two_word ^^ 6) w = five_wake_issued 0 (Suc k) T @ rest"
    using issued by simp
qed

ML \<open>
  val checked = @{thms five_wake_grammar_negative five_wake_grammar_tight_cone
    five_wake_grammar_six_pair_head five_wake_grammar_period_step
    five_wake_grammar_period_iterate five_wake_periodic_checked_prefix
    five_wake_grammar_checked_return five_wake_grammar_source_prefix
    five_wake_checked_periodic_source_head five_wake_grammar_physical_normalization
    five_wake_grammar_six_pair_width five_wake_anchored_period_digit
    five_wake_anchored_grammar_source five_wake_anchored_checked_source_head
    five_wake_anchored_physical_return_guard};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted wake grammar halo";
\<close>

end
