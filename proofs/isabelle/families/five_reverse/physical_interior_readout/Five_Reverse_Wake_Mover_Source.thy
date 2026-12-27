theory Five_Reverse_Wake_Mover_Source
  imports Five_Reverse_Wake_Grammar_Compiler
begin

text \<open>The existing ordered mover supplies two new clear digits at
its left seam. Each physical pair consumes one finite mover block in this
conservative prefix contract; no infinite source is assumed.\<close>

definition five_wake_clear_supplier :: "nat list" where
  "five_wake_clear_supplier = [2,9,7,0]"

lemma five_wake_supplier_conjugate:
  "[2,9] @ concat (replicate n [7,0,2,9]) =
    concat (replicate n five_wake_clear_supplier) @ [2,9]"
  by (induction n) (simp_all add: five_wake_clear_supplier_def append_assoc)

lemma five_wake_supplier_scan_blocks:
  "five_wake_scan 7 0 (concat (replicate n five_wake_clear_supplier)) =
    (concat (replicate n [7,0,2,9]),(7,0))"
  by (induction n) (simp_all add: five_wake_clear_supplier_def five_wake_scan_append
    five_point_stencil_def Let_def)

lemma five_wake_supplier_scan:
  "five_wake_scan 3 3 (concat (replicate (Suc n) five_wake_clear_supplier)) =
    ([3,3] @ concat (replicate n five_wake_clear_supplier) @ [2,9],(7,0))"
proof -
  have first: "five_wake_scan 3 3 five_wake_clear_supplier = ([3,3,2,9],(7,0))"
    by (simp add: five_wake_clear_supplier_def five_point_stencil_def Let_def)
  have joined: "[3,3,2,9] @ concat (replicate n [7,0,2,9]) =
      [3,3] @ concat (replicate n five_wake_clear_supplier) @ [2,9]"
    using five_wake_supplier_conjugate[of n] by (simp add: append_assoc)
  show ?thesis
    by (simp only: replicate.simps concat.simps five_wake_scan_append first
      five_wake_supplier_scan_blocks Let_def fst_conv snd_conv joined)
qed

lemma five_wake_append_supplier:
  assumes start: "five_wake_scan 0 0 xs = (ys,(3,3))"
  shows "five_wake_scan 0 0 (xs @ concat (replicate (Suc m) five_wake_clear_supplier)) =
    (ys @ [3,3] @ concat (replicate m five_wake_clear_supplier) @ [2,9],(7,0))"
  by (simp only: five_wake_scan_append start Let_def fst_conv snd_conv five_wake_supplier_scan)

lemma five_wake_scan_prefix_digit:
  assumes "i < length xs"
  shows "fst (five_wake_scan 0 0 (xs @ ys)) ! i = fst (five_wake_scan 0 0 xs) ! i"
  using assms by (simp add: five_wake_scan_append Let_def nth_append)

theorem five_wake_supplied_physical_step:
  fixes w suffix :: "nat list" and p k h m :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ suffix"
  shows "\<exists>tail. five_point_two_word w =
    five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2] @ tail"
proof -
  let ?m = "2*h-1"
  let ?base = "five_wake_edge p @ concat (replicate k five_wake_word) @ [3,3] @ replicate ?m 3"
  let ?ret = "five_wake_edge ((p+1) mod 6) @
      concat (replicate (k + (if p=5 then 1 else 0)) five_wake_word) @ replicate ?m 3"
  let ?supply = "concat (replicate (Suc m) five_wake_clear_supplier)"
  let ?issued_input = "?base @ ?supply"
  let ?target = "five_wake_issued ((p+1) mod 6) (k + (if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2]"
  have count: "2*h+1 = 2+?m" using clear by arith
  have count': "2*h+1 = ?m+2" using clear by arith
  have two: "replicate 2 (3::nat) = [3,3]" by (simp add: numeral_eq_Suc)
  have split: "w = ?issued_input @ suffix"
    using source by (simp only: five_wake_issued_def count replicate_add two append_assoc)
  have shape: "?target = ?ret @ [3,3] @ concat (replicate m five_wake_clear_supplier) @ [2]"
    by (simp only: five_wake_issued_def count' replicate_add two append_assoc)
  have base_scan: "five_wake_scan 0 0 ?base =
      (replicate (five_wake_trim p) 0 @ ?ret,(3,3))"
    by (rule five_wake_finite_scan[OF phase])
  have scan: "five_wake_scan 0 0 ?issued_input =
      (replicate (five_wake_trim p) 0 @ ?target @ [9],(7,0))"
    apply (subst five_wake_append_supplier[OF base_scan])
    by (simp only: shape append_assoc append.simps)
  have lengths: "length ?issued_input = five_wake_trim p + length ?target + 1"
    using arg_cong[OF scan, where f="\<lambda>q. length (fst q)"] by simp
  have initial: "w = five_wake_issued p k h @
      (concat (replicate (Suc m) five_wake_clear_supplier) @ suffix)"
    using source by (simp only: append_assoc)
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and trim: "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) = five_wake_trim p"
    using five_wake_issued_border_trim[OF phase initial] by blast+
  have cells: "fringe_cell (five_point_two_word w) (int j) = ?target ! j"
    if bound: "j < length ?target" for j
  proof -
    have index: "j + five_wake_trim p < length ?issued_input" using bound lengths by arith
    have scan_digit: "fst (five_wake_scan 0 0 ?issued_input) ! (j + five_wake_trim p) = ?target ! j"
      using scan bound by (simp add: nth_append)
    have issued_input: "fst (five_wake_scan 0 0 w) ! (j + five_wake_trim p) = ?target ! j"
      unfolding split by (rule trans[OF five_wake_scan_prefix_digit[OF index] scan_digit])
    have within: "j + five_wake_trim p < length w" using index split by simp
    have raw: "five_clearance_step (fringe_cell w) (int (j + five_wake_trim p)) = ?target ! j"
      using five_wake_scan_fringe[OF within] issued_input by simp
    show ?thesis using fringe_two_word[OF dec border trim[symmetric], of "int j"] raw
      by (simp add: five_clearance_step_def algebra_simps)
  qed
  have nonempty: "?target \<noteq> []" and last: "last ?target \<noteq> 0" by simp_all
  obtain tail where "five_point_two_word w = ?target @ tail"
    using five_wake_prefix_from_fringe[OF nonempty last cells] by blast
  then show ?thesis by (auto simp only: append_assoc)
qed

text \<open>Repeated supply is bounded by the actual number of mover
blocks. The physical clear-run budget is unchanged at each funded pair.\<close>

theorem five_wake_supplied_physical_horizon:
  fixes w suffix :: "nat list" and p k h m n :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate m five_wake_clear_supplier) @ suffix"
    and clock_bound: "n \<le> m"
  shows "\<exists>tail. (five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (m-n) five_wake_clear_supplier) @ tail"
  using clock_bound
proof (induction n)
  case 0
  show ?case using source phase by simp
next
  case (Suc n)
  have earlier_bound: "n \<le> m" and remaining: "m-n = Suc (m-Suc n)"
    using Suc.prems by arith+
  obtain tail where prior: "(five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (m-n) five_wake_clear_supplier) @ tail"
    using Suc.IH[OF earlier_bound] by blast
  have current: "(five_point_two_word ^^ n) w =
    five_wake_issued ((p+n) mod 6) (k+(p+n) div 6) h @
      concat (replicate (Suc (m-Suc n)) five_wake_clear_supplier) @ tail"
    using prior by (simp only: remaining)
  have pbound: "(p+n) mod 6 < 6" by simp
  have decimal: "reflected_decimal ((five_point_two_word ^^ n) w)"
    by (rule five_wake_iterated_pair_decimal[OF dec])
  obtain tail' where next_source: "five_point_two_word ((five_point_two_word ^^ n) w) =
    five_wake_issued ((((p+n) mod 6)+1) mod 6)
      (k+(p+n) div 6 + (if (p+n) mod 6=5 then 1 else 0)) h @
      concat (replicate (m-Suc n) five_wake_clear_supplier) @ [2] @ tail'"
    using five_wake_supplied_physical_step[OF pbound decimal clear current] by blast
  have phase_step: "(((p+n) mod 6)+1) mod 6 = (p+Suc n) mod 6" by presburger
  have block_step: "(p+n) div 6 + (if (p+n) mod 6=5 then 1 else 0) = (p+Suc n) div 6"
    by presburger
  show ?case by (rule exI[of _ "[2] @ tail'"]) (use next_source in
    \<open>simp only: funpow.simps comp_apply phase_step block_step add.assoc append_assoc\<close>)
qed

text \<open>A physical high face remains an image after each ordered pair.
Its finite dependency cone therefore does not depend on how the low wake
obtained its clearance. The separate supplied-wake theorem provides the
actual low source and its finite clock.\<close>

theorem five_wake_image_grammar_tight_cone:
  fixes w :: "nat list" and n d :: nat and j :: int and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and image: "five_point_image (decimal_lsd_value w)"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and size: "2 \<le> d"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*n) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and low: "0 \<le> j" and high: "j < int d"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) j =
    (five_wake_grammar_step ^^ n) G j"
  using size initial low high
proof (induction n arbitrary: d j)
  case 0
  have equal: "five_high_physical_face w j = G j"
    by (rule "0.prems"(2)) (use "0.prems"(3,4) in simp_all)
  show ?case using equal by simp
next
  case (Suc n)
  have larger: "2 \<le> d+2" using Suc.prems(1) by arith
  have window: "five_high_physical_face ((five_point_two_word ^^ n) w) x =
      (five_wake_grammar_step ^^ n) G x"
    if "-2 \<le> x" "x \<le> int d+1" for x :: int
  proof (cases "x < 0")
    case True
    have zero: "(five_wake_grammar_step ^^ n) G x = 0"
      by (rule five_wake_grammar_negative[OF exterior True])
    show ?thesis using True zero by (simp add: five_high_physical_face_def fringe_cell_def)
  next
    case False
    have nonnegative: "0 \<le> x" using False by arith
    have fit: "x < int (d+2)" using that(2) by simp
    have prefix: "five_high_physical_face w y = G y"
      if "0 \<le> y" "y < int ((d+2)+2*n)" for y :: int
    proof -
      have limit: "y < int (d+2*Suc n)" using that(2) by (simp add: algebra_simps)
      show ?thesis by (rule Suc.prems(2)[OF that(1) limit])
    qed
    show ?thesis by (rule Suc.IH[OF larger prefix nonnegative fit])
  qed
  have step: "five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
  proof (rule five_high_ordered_demand_congruence(2)
      [where H="five_high_physical_face ((five_point_two_word ^^ n) w)"
        and K="(five_wake_grammar_step ^^ n) G" and m=d and j=j])
    show "2 \<le> d" by (rule Suc.prems(1))
  next
    fix x assume "-2 \<le> x" "x \<le> int d+1"
    show "five_high_physical_face ((five_point_two_word ^^ n) w) x =
        (five_wake_grammar_step ^^ n) G x" by (rule window[OF \<open>-2 \<le> x\<close> \<open>x \<le> int d+1\<close>])
  next
    show "0 \<le> j" by (rule Suc.prems(3))
  next
    show "j < int d" by (rule Suc.prems(4))
  qed
  note current = five_high_face_iterate_physical[OF dec canonical image, where n=n]
  note following = five_high_face_iterate_physical[OF dec canonical image, where n="Suc n"]
  have physical_next: "five_high_physical_face ((five_point_two_word ^^ Suc n) w) j =
      five_high_face_step (five_high_physical_face ((five_point_two_word ^^ n) w)) j"
    using current following by (simp only: funpow.simps comp_apply)
  have outer: "five_wake_grammar_step ((five_wake_grammar_step ^^ n) G) j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
    using Suc.prems(3) by (simp only: five_wake_grammar_step_def; simp)
  have grammar_next: "(five_wake_grammar_step ^^ Suc n) G j =
      five_high_face_step ((five_wake_grammar_step ^^ n) G) j"
    using outer by (simp only: funpow.simps comp_apply)
  show ?case using physical_next step grammar_next by simp
qed

corollary five_wake_supplied_cyclic_ordered_faces:
  fixes w suffix :: "nat list" and k h m n d :: nat and j :: int and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @ concat (replicate m five_wake_clear_supplier) @ suffix"
    and funded: "n+6 \<le> m" and size: "4 \<le> d"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*(n+6)) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
    and low: "0 \<le> j" and high: "j < int d"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      five_high_physical_face ((five_point_two_word ^^ (n+6)) w) j"
    "reflected_padded_source ((five_point_two_word ^^ n) w) 0 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 0"
    "reflected_padded_source ((five_point_two_word ^^ n) w) 1 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 1"
    "\<exists>tail. (five_point_two_word ^^ (n+6)) w =
      five_wake_issued ((n+6) mod 6) (k+(n+6) div 6) h @
        concat (replicate (m-(n+6)) five_wake_clear_supplier) @ tail"
proof -
  have original: "w = five_wake_issued 0 k h @
      (concat (replicate m five_wake_clear_supplier) @ suffix)"
    using source by (simp only: append_assoc)
  have zero: "(0::nat) < 6" by simp
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF zero original] by blast
  have image: "five_point_image (decimal_lsd_value w)" by (rule five_wake_border_image[OF dec border])
  have active: "n \<le> m" using funded by arith
  note earlier_bound = five_wake_supplied_physical_horizon[OF zero dec clear source active]
  note after = five_wake_supplied_physical_horizon[OF zero dec clear source funded]
  have size': "2 \<le> d" using size by arith
  have prefix: "five_high_physical_face w x = G x"
    if "0 \<le> x" "x < int (d+2*n)" for x
  proof -
    have bound: "d+2*n \<le> d+2*(n+6)" by simp
    have cast_bound: "int (d+2*n) \<le> int (d+2*(n+6))" using bound by simp
    have limit: "x < int (d+2*(n+6))" using that(2) cast_bound by linarith
    show ?thesis by (rule initial[OF that(1) limit])
  qed
  note first = five_wake_image_grammar_tight_cone
    [where w=w and n=n and d=d and j=j and G=G,
      OF dec canonical image exterior size' prefix low high]
  note second = five_wake_image_grammar_tight_cone
    [where w=w and n="n+6" and d=d and j=j and G=G,
      OF dec canonical image exterior size' initial low high]
  have periodic: "(five_wake_grammar_step ^^ (n+6)) G = (five_wake_grammar_step ^^ n) G"
    using returns by (simp only: funpow_add comp_apply)
  show "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      five_high_physical_face ((five_point_two_word ^^ (n+6)) w) j"
    using first second periodic by simp
  obtain us where us: "(five_point_two_word ^^ n) w = five_wake_issued (n mod 6) (k+n div 6) h @ us"
    using earlier_bound by (auto simp: append_assoc)
  obtain vs where vs: "(five_point_two_word ^^ (n+6)) w =
      five_wake_issued (n mod 6) (k+(n+6) div 6) h @ vs"
    using after by (auto simp: append_assoc)
  have phase: "n mod 6 < 6" by simp
  note ports = five_wake_same_phase_low_port[OF phase us vs]
  show "reflected_padded_source ((five_point_two_word ^^ n) w) 0 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 0" by (rule conjunct1[OF ports])
  show "reflected_padded_source ((five_point_two_word ^^ n) w) 1 =
      reflected_padded_source ((five_point_two_word ^^ (n+6)) w) 1" by (rule conjunct2[OF ports])
  show "\<exists>tail. (five_point_two_word ^^ (n+6)) w =
      five_wake_issued ((n+6) mod 6) (k+(n+6) div 6) h @
        concat (replicate (m-(n+6)) five_wake_clear_supplier) @ tail"
    using after by simp
qed

text \<open>Equality of the actual ordered low ports and the two actual
high inlet digits determines both physical width events.\<close>

lemma five_point_ordered_width_channels:
  fixes u v :: "nat list"
  assumes udec: "reflected_decimal u" and vdec: "reflected_decimal v"
    and ucanon: "reflected_trim_high u = u" and vcanon: "reflected_trim_high v = v"
    and uborder: "five_point_border (reflected_padded_source u 0) (reflected_padded_source u 1)"
    and vborder: "five_point_border (reflected_padded_source v 0) (reflected_padded_source v 1)"
    and low0: "reflected_padded_source u 0 = reflected_padded_source v 0"
    and low1: "reflected_padded_source u 1 = reflected_padded_source v 1"
    and high0: "five_high_physical_face u 0 = five_high_physical_face v 0"
    and high1: "five_high_physical_face u 1 = five_high_physical_face v 1"
  shows "five_wake_tick_channels u = five_wake_tick_channels v"
proof -
  let ?um = "reflected_physical_word 5 u"
  let ?vm = "reflected_physical_word 5 v"
  have first: "int (length ?um) - int (length u) = int (length ?vm) - int (length v)"
    using fringe_step_width[OF udec uborder] fringe_step_width[OF vdec vborder]
    by (simp only: low0 low1; linarith)
  have uimage: "five_point_image (decimal_lsd_value u)" by (rule five_wake_border_image[OF udec uborder])
  have vimage: "five_point_image (decimal_lsd_value v)" by (rule five_wake_border_image[OF vdec vborder])
  have umdec: "reflected_decimal ?um" by (rule five_point_physical_decimal[OF udec])
  have vmdec: "reflected_decimal ?vm" by (rule five_point_physical_decimal[OF vdec])
  have umimage: "five_point_image (decimal_lsd_value ?um)" by (rule fringe_image_step[OF udec ucanon uimage])
  have vmimage: "five_point_image (decimal_lsd_value ?vm)" by (rule fringe_image_step[OF vdec vcanon vimage])
  have umborder: "five_point_border (reflected_padded_source ?um 0) (reflected_padded_source ?um 1)"
    by (rule fringe_image_border[OF umdec umimage])
  have vmborder: "five_point_border (reflected_padded_source ?vm 0) (reflected_padded_source ?vm 1)"
    by (rule fringe_image_border[OF vmdec vmimage])
  have utrim: "five_point_trim (reflected_padded_source ?um 0) (reflected_padded_source ?um 1) =
      five_high_face_trim (five_high_physical_face u)"
    using five_physical_high_face_action(2)[OF udec ucanon uborder]
    by (simp only: five_high_face_trim_def five_high_physical_face_def)
  have vtrim: "five_point_trim (reflected_padded_source ?vm 0) (reflected_padded_source ?vm 1) =
      five_high_face_trim (five_high_physical_face v)"
    using five_physical_high_face_action(2)[OF vdec vcanon vborder]
    by (simp only: five_high_face_trim_def five_high_physical_face_def)
  have trim: "five_high_face_trim (five_high_physical_face u) =
      five_high_face_trim (five_high_physical_face v)"
    by (simp only: five_high_face_trim_def high0 high1)
  have second: "int (length (five_point_two_word u)) - int (length ?um) =
      int (length (five_point_two_word v)) - int (length ?vm)"
    using fringe_step_width[OF umdec umborder] fringe_step_width[OF vmdec vmborder]
      utrim vtrim trim by (simp only: five_point_two_word_def; linarith)
  have first_neg: "int (length u) - int (length ?um) = int (length v) - int (length ?vm)"
    using first by linarith
  have second_neg: "int (length ?um) - int (length (five_point_two_word u)) =
      int (length ?vm) - int (length (five_point_two_word v))" using second by linarith
  show ?thesis by (simp only: five_wake_tick_channels_def first first_neg second second_neg)
qed

corollary five_wake_supplied_cyclic_width_channels:
  fixes w suffix :: "nat list" and k h m n d :: nat and G :: "int \<Rightarrow> nat"
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and clear: "1 \<le> h"
    and source: "w = five_wake_issued 0 k h @ concat (replicate m five_wake_clear_supplier) @ suffix"
    and funded: "n+6 \<le> m" and size: "4 \<le> d"
    and exterior: "\<And>x. x < 0 \<Longrightarrow> G x = 0"
    and initial: "\<And>x. 0 \<le> x \<Longrightarrow> x < int (d+2*(n+6)) \<Longrightarrow>
      five_high_physical_face w x = G x"
    and returns: "(five_wake_grammar_step ^^ 6) G = G"
  shows "five_wake_tick_channels ((five_point_two_word ^^ n) w) =
    five_wake_tick_channels ((five_point_two_word ^^ (n+6)) w)"
proof -
  let ?u = "(five_point_two_word ^^ n) w"
  let ?v = "(five_point_two_word ^^ (n+6)) w"
  have bound: "(0::nat) < 6" by simp
  have earlier_bound: "n \<le> m" using funded by arith
  note left = five_wake_supplied_physical_horizon[OF bound dec clear source earlier_bound]
  note right = five_wake_supplied_physical_horizon[OF bound dec clear source funded]
  obtain us where us: "?u = five_wake_issued (n mod 6) (k+n div 6) h @ us"
    using left by (auto simp: append_assoc)
  obtain vs where vs: "?v = five_wake_issued (n mod 6) (k+(n+6) div 6) h @ vs"
    using right by (auto simp: append_assoc)
  have phase: "n mod 6 < 6" by simp
  have uborder: "five_point_border (reflected_padded_source ?u 0) (reflected_padded_source ?u 1)"
    using five_wake_issued_border_trim[OF phase us] by blast
  have vborder: "five_point_border (reflected_padded_source ?v 0) (reflected_padded_source ?v 1)"
    using five_wake_issued_border_trim[OF phase vs] by blast
  note ports = five_wake_same_phase_low_port[OF phase us vs]
  have udec: "reflected_decimal ?u" by (rule five_wake_iterated_pair_decimal[OF dec])
  have vdec: "reflected_decimal ?v" by (rule five_wake_iterated_pair_decimal[OF dec])
  have canon: "reflected_trim_high ((five_point_two_word ^^ t) w) = (five_point_two_word ^^ t) w" for t
    by (cases t) (simp_all add: canonical five_point_two_canonical funpow.simps)
  have dcast: "(4::int) \<le> int d" using size by simp
  have zero: "(0::int) < int d" using dcast by linarith
  have one: "(1::int) < int d" using dcast by linarith
  note high0 = five_wake_supplied_cyclic_ordered_faces(1)
    [where w=w and suffix=suffix and k=k and h=h and m=m and n=n and d=d and G=G and j=0,
      OF dec canonical clear source funded size exterior initial returns _ zero]
  note high1 = five_wake_supplied_cyclic_ordered_faces(1)
    [where w=w and suffix=suffix and k=k and h=h and m=m and n=n and d=d and G=G and j=1,
      OF dec canonical clear source funded size exterior initial returns _ one]
  have h0: "five_high_physical_face ?u 0 = five_high_physical_face ?v 0" by (rule high0; simp)
  have h1: "five_high_physical_face ?u 1 = five_high_physical_face ?v 1" by (rule high1; simp)
  show ?thesis by (rule five_point_ordered_width_channels
    [OF udec vdec canon canon uborder vborder conjunct1[OF ports] conjunct2[OF ports] h0 h1])
qed

ML \<open>
  val checked = @{thms five_wake_supplier_scan
    five_wake_supplied_physical_step five_wake_supplied_physical_horizon
    five_wake_image_grammar_tight_cone
    five_wake_supplied_cyclic_ordered_faces five_point_ordered_width_channels
    five_wake_supplied_cyclic_width_channels};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted wake grammar compiler";
\<close>

end
