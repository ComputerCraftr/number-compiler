theory Five_Reverse_Wake_Ordered_Width_Transport
  imports Five_Reverse_Wake_Ordered_Source_Step
begin

text \<open>Two actual source faces with the same demanded head and halo have
the same ordered trim stream and width effect over the admitted horizon.
This is conditional on source-issued face equality; neither a return nor a
future source is manufactured by this theorem.\<close>

theorem five_wake_ordered_width_transport:
  fixes w v ws vs :: "nat list" and k l T n :: nat
  assumes wdec: "reflected_decimal w" and wcanon: "reflected_trim_high w = w"
    and wsource: "w = five_wake_issued 0 k T @ ws"
    and vdec: "reflected_decimal v" and vcanon: "reflected_trim_high v = v"
    and vsource: "v = five_wake_issued 0 l T @ vs"
    and time: "n \<le> T"
    and halo: "\<And>x. 0 \<le> x \<Longrightarrow> x \<le> 2*int T+3 \<Longrightarrow>
      five_high_physical_face w x = five_high_physical_face v x"
  shows "int (length ((five_point_two_word ^^ n) w)) - int (length w) =
      int (length ((five_point_two_word ^^ n) v)) - int (length v)"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    "\<exists>tail. (five_point_two_word ^^ n) v =
      five_wake_issued (n mod 6) (l+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  have trim: "five_high_face_trim ((five_high_face_step ^^ i) (five_high_physical_face w)) =
      five_high_face_trim ((five_high_face_step ^^ i) (five_high_physical_face v))"
    if "i < n" for i
  proof -
    have limit: "i \<le> T" using that time by arith
    have same: "five_high_physical_face w x = five_high_physical_face v x"
      if "0 \<le> x" "x \<le> int (2::nat) + 2*int i + 1" for x :: int
    proof -
      have upper: "x \<le> 2*int T+3" using that(2) limit by linarith
      show ?thesis by (rule halo[OF that(1) upper])
    qed
    have heads: "five_high_physical_face ((five_point_two_word ^^ i) w) x =
        five_high_physical_face ((five_point_two_word ^^ i) v) x"
      if "0 \<le> x" "x < 2" for x :: int
      by (rule five_wake_source_ordered_horizon
        [OF wdec wcanon wsource vdec vcanon vsource limit, where m=2 and j=x])
         (use same that in auto)
    have zero: "five_high_physical_face ((five_point_two_word ^^ i) w) 0 =
        five_high_physical_face ((five_point_two_word ^^ i) v) 0" by (rule heads) simp_all
    have one: "five_high_physical_face ((five_point_two_word ^^ i) w) 1 =
        five_high_physical_face ((five_point_two_word ^^ i) v) 1" by (rule heads) simp_all
    have physical: "five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ i) w)) =
        five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ i) v))"
      by (simp only: five_high_face_trim_def zero one)
    note wf = five_wake_composite_source_faces(1)[OF wdec wcanon wsource limit]
    note vf = five_wake_composite_source_faces(1)[OF vdec vcanon vsource limit]
    show ?thesis using physical by (simp only: wf[symmetric] vf[symmetric])
  qed
  have sums: "five_high_trim_sum (five_high_physical_face w) n =
      five_high_trim_sum (five_high_physical_face v) n"
    unfolding five_high_trim_sum_def by (rule sum.cong[OF refl]) (use trim in auto)
  note ww = five_wake_physical_accumulated_width[OF wdec wcanon wsource time]
  note vw = five_wake_physical_accumulated_width[OF vdec vcanon vsource time]
  show "int (length ((five_point_two_word ^^ n) w)) - int (length w) =
      int (length ((five_point_two_word ^^ n) v)) - int (length v)"
    using ww vw sums by linarith
  note wa = five_wake_composite_source_faces[OF wdec wcanon wsource time]
  note va = five_wake_composite_source_faces[OF vdec vcanon vsource time]
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail" by (rule wa(2))
  show "\<exists>tail. (five_point_two_word ^^ n) v =
      five_wake_issued (n mod 6) (l+n div 6) (T-n) @ tail" by (rule va(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule wa(3))
qed

text \<open>The runtime head count covers the two demanded head cells and
both additional cells exposed per pair, including the trim-dependent inlet.
The low-source premises remain physical source obligations; the compared
heads do not imply a whole-face return.\<close>

theorem five_wake_checked_head_finite_reissue:
  fixes w v ws vs :: "nat list" and k l T n :: nat
  assumes wdec: "reflected_decimal w" and wcanon: "reflected_trim_high w = w"
    and wsource: "w = five_wake_issued 0 k T @ ws"
    and vdec: "reflected_decimal v" and vcanon: "reflected_trim_high v = v"
    and vsource: "v = five_wake_issued 0 l T @ vs"
    and time: "n \<le> T"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length v"
    and head: "take (4+2*T) (rev w) = take (4+2*T) (rev v)"
  shows "int (length ((five_point_two_word ^^ n) w)) - int (length w) =
      int (length ((five_point_two_word ^^ n) v)) - int (length v)"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    "\<exists>tail. (five_point_two_word ^^ n) v =
      five_wake_issued (n mod 6) (l+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    "\<And>j. j < 2*(T-n)+2 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ n) v) (int j)"
proof -
  have halo: "five_high_physical_face w x = five_high_physical_face v x"
    if lower: "0 \<le> x" and upper: "x \<le> 2*int T+3" for x :: int
  proof -
    let ?q = "nat x"
    have cast: "int ?q = x" using lower by simp
    have index: "?q < 4+2*T" using upper cast by linarith
    have wi: "?q < length w" and vi: "?q < length v"
      using index wwidth vwidth by arith+
    have digit: "rev w ! ?q = rev v ! ?q"
      using arg_cong[OF head, where f="\<lambda>xs. xs ! ?q"] index by simp
    show ?thesis using digit wi vi lower
      by (simp add: five_high_physical_face_def fringe_cell_def reflected_padded_source_def)
  qed
  note result = five_wake_ordered_width_transport
    [OF wdec wcanon wsource vdec vcanon vsource time halo]
  show "int (length ((five_point_two_word ^^ n) w)) - int (length w) =
      int (length ((five_point_two_word ^^ n) v)) - int (length v)" by (rule result(1))
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail" by (rule result(2))
  show "\<exists>tail. (five_point_two_word ^^ n) v =
      five_wake_issued (n mod 6) (l+n div 6) (T-n) @ tail" by (rule result(3))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule result(4))
  fix j :: nat
  assume index: "j < 2*(T-n)+2"
  let ?m = "2*(T-n)+2"
  have size: "2 \<le> ?m" by simp
  have low: "0 \<le> int j" by simp
  have high: "int j < int ?m" using index by simp
  have same: "five_high_physical_face w x = five_high_physical_face v x"
    if lower: "0 \<le> x" and upper: "x \<le> int ?m + 2*int n + 1" for x :: int
  proof -
    have difference: "int (T-n) = int T - int n" using time by simp
    have limit: "x \<le> 2*int T+3" using upper difference by linarith
    show ?thesis by (rule halo[OF lower limit])
  qed
  show "five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ n) v) (int j)"
    by (rule five_wake_source_ordered_horizon
      [OF wdec wcanon wsource vdec vcanon vsource time size same low high])
qed

text \<open>The second low wake is not an assumed return. It is issued by
the actual six-pair physical successor. The compared emitted word must still
be identified with that successor by its own source implementation proof.\<close>

corollary five_wake_six_pair_head_finite_reissue:
  fixes w suffix :: "nat list" and k T n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and time: "n \<le> T"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    and head: "take (4+2*T) (rev w) =
      take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
  shows "int (length ((five_point_two_word ^^ n) w)) - int (length w) =
      int (length ((five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w))) -
        int (length ((five_point_two_word ^^ 6) w))"
    "\<exists>tail. (five_point_two_word ^^ 6) w = five_wake_issued 0 (Suc k) T @ tail"
    "\<exists>tail. (five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w) =
      five_wake_issued (n mod 6) (Suc k+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    "\<And>j. j < 2*(T-n)+2 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w)) (int j)"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
proof -
  let ?v = "(five_point_two_word ^^ 6) w"
  have split: "2*(6+T)+1 = (2*T+1)+12" by arith
  have wsource: "w = five_wake_issued 0 k T @ (replicate 12 3 @ suffix)"
    using source by (simp only: five_wake_issued_def split replicate_add append_assoc)
  have six: "6 \<le> 6+T" by simp
  note physical = five_wake_composite_source_faces[OF dec canonical source six]
  have reissued: "\<exists>tail. ?v = five_wake_issued 0 (Suc k) T @ tail"
    using physical(2) by simp
  obtain tail where vsource: "?v = five_wake_issued 0 (Suc k) T @ tail"
    using reissued by (rule exE)
  have all_decimal: "reflected_decimal ((five_point_two_word ^^ q) w)" for q :: nat
  proof (induction q)
    case 0 then show ?case using dec by simp
  next
    case (Suc q)
    show ?case using five_point_two_decimal[OF Suc.IH]
      by (simp only: funpow.simps comp_apply)
  qed
  have positive_canonical: "reflected_trim_high ((five_point_two_word ^^ q) w) =
      (five_point_two_word ^^ q) w" if "0 < q" for q :: nat
  proof (cases q)
    case 0 then show ?thesis using that by simp
  next
    case (Suc p)
    show ?thesis using five_point_two_canonical[of "(five_point_two_word ^^ p) w"]
      by (simp only: Suc funpow.simps comp_apply)
  qed
  have vdec: "reflected_decimal ?v" by (rule all_decimal)
  have vcanon: "reflected_trim_high ?v = ?v" by (rule positive_canonical) simp
  note result = five_wake_checked_head_finite_reissue
    [OF dec canonical wsource vdec vcanon vsource time wwidth vwidth head]
  show "int (length ((five_point_two_word ^^ n) w)) - int (length w) =
      int (length ((five_point_two_word ^^ n) ?v)) - int (length ?v)" by (rule result(1))
  show "\<exists>tail. ?v = five_wake_issued 0 (Suc k) T @ tail" by (rule reissued)
  show "\<exists>tail. (five_point_two_word ^^ n) ?v =
      five_wake_issued (n mod 6) (Suc k+n div 6) (T-n) @ tail" by (rule result(3))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule result(4))
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail" by (rule result(2))
  show "\<And>j. j < 2*(T-n)+2 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ n) ?v) (int j)" by (rule result(5))
qed

text \<open>A finite six-pair action composes by quotient and remainder.
The bound is essential: it applies the checked source relation only where
its issued clearance remains available.\<close>

lemma five_six_width_quotient_remainder:
  fixes W :: "nat \<Rightarrow> int" and T q r :: nat
  assumes step: "\<And>i. i \<le> T \<Longrightarrow> W (i+6)-W 6 = W i-W 0"
    and remainder: "r < 6" and covered: "6*q+r \<le> T+6"
  shows "W (6*q+r)-W 0 = int q * (W 6-W 0) + (W r-W 0)"
  using covered
proof (induction q)
  case 0
  then show ?case by simp
next
  case (Suc q)
  have before: "6*q+r \<le> T" using Suc.prems by arith
  have earlier: "6*q+r \<le> T+6" using before by arith
  note prior = Suc.IH[OF earlier]
  note advanced = step[OF before]
  have index: "6*Suc q+r = (6*q+r)+6" by arith
  have scale: "int (Suc q) * (W 6-W 0) = int q * (W 6-W 0) + (W 6-W 0)"
    by (simp add: distrib_right)
  show ?case unfolding index scale using prior advanced by linarith
qed

lemma five_wake_six_pair_width_step:
  fixes w suffix :: "nat list" and k T i :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and time: "i \<le> T"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    and head: "take (4+2*T) (rev w) =
      take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
  shows "int (length ((five_point_two_word ^^ (i+6)) w)) -
      int (length ((five_point_two_word ^^ 6) w)) =
    int (length ((five_point_two_word ^^ i) w)) - int (length w)"
proof -
  note transported = five_wake_six_pair_head_finite_reissue(1)
    [OF dec canonical source time wwidth vwidth head]
  have power: "(five_point_two_word ^^ (i+6)) w =
      (five_point_two_word ^^ i) ((five_point_two_word ^^ 6) w)"
    by (simp only: funpow_add comp_apply)
  show ?thesis using transported by (simp only: power; linarith)
qed

corollary five_wake_six_pair_width_quotient_remainder:
  fixes w suffix :: "nat list" and k T n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and time: "n \<le> T+6"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    and head: "take (4+2*T) (rev w) =
      take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
  defines "W \<equiv> \<lambda>i. int (length ((five_point_two_word ^^ i) w))"
  shows "W n-W 0 = int (n div 6) * (W 6-W 0) + (W (n mod 6)-W 0)"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (6+T-n) @ tail"
    "0 \<le> int (2*(6+T)+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  have step: "W (i+6)-W 6 = W i-W 0" if "i \<le> T" for i
    using five_wake_six_pair_width_step[OF dec canonical source that wwidth vwidth head]
    by (simp only: W_def funpow.simps(1) id_apply)
  have decomposition: "6*(n div 6)+n mod 6 = n"
    using div_mult_mod_eq[of n 6] by (simp only: mult.commute)
  have rem: "n mod 6 < 6" by simp
  have covered: "6*(n div 6)+n mod 6 \<le> T+6" using time by (simp only: decomposition)
  note result = five_six_width_quotient_remainder[OF step rem covered]
  show "W n-W 0 = int (n div 6) * (W 6-W 0) + (W (n mod 6)-W 0)"
    using result by (simp only: decomposition)
  have issued_time: "n \<le> 6+T" using time by arith
  note physical = five_wake_composite_source_faces[OF dec canonical source issued_time]
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (6+T-n) @ tail" by (rule physical(2))
  show "0 \<le> int (2*(6+T)+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule physical(3))
qed

lemma five_six_pair_effects_periodic:
  fixes W :: "nat \<Rightarrow> int" and T i :: nat
  assumes step: "\<And>j. j \<le> T \<Longrightarrow> W (j+6)-W 6 = W j-W 0"
    and covered: "Suc i \<le> T"
  shows "W (Suc (i+6))-W (i+6) = W (Suc i)-W i"
    "max 0 (W (Suc (i+6))-W (i+6)) = max 0 (W (Suc i)-W i)"
    "max 0 (W (i+6)-W (Suc (i+6))) = max 0 (W i-W (Suc i))"
proof -
  have i: "i \<le> T" using covered by arith
  note first = step[OF i]
  note second = step[OF covered]
  have index: "Suc (i+6) = Suc i+6" by arith
  have delta: "W (Suc (i+6))-W (i+6) = W (Suc i)-W i"
    using first second by (simp only: index; linarith)
  show "W (Suc (i+6))-W (i+6) = W (Suc i)-W i" by (rule delta)
  show "max 0 (W (Suc (i+6))-W (i+6)) = max 0 (W (Suc i)-W i)"
    by (simp only: delta)
  have opposite: "W (i+6)-W (Suc (i+6)) = W i-W (Suc i)"
    using delta by linarith
  show "max 0 (W (i+6)-W (Suc (i+6))) = max 0 (W i-W (Suc i))"
    by (simp only: opposite)
qed

corollary five_wake_six_pair_effects_periodic:
  fixes w suffix :: "nat list" and k T i :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and covered: "Suc i \<le> T"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    and head: "take (4+2*T) (rev w) =
      take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
  defines "W \<equiv> \<lambda>j. int (length ((five_point_two_word ^^ j) w))"
  shows "W (Suc (i+6))-W (i+6) = W (Suc i)-W i"
    "max 0 (W (Suc (i+6))-W (i+6)) = max 0 (W (Suc i)-W i)"
    "max 0 (W (i+6)-W (Suc (i+6))) = max 0 (W i-W (Suc i))"
proof -
  have step: "W (j+6)-W 6 = W j-W 0" if "j \<le> T" for j
    using five_wake_six_pair_width_step[OF dec canonical source that wwidth vwidth head]
    by (simp only: W_def funpow.simps(1) id_apply)
  note result = five_six_pair_effects_periodic[OF step covered]
  show "W (Suc (i+6))-W (i+6) = W (Suc i)-W i" by (rule result(1))
  show "max 0 (W (Suc (i+6))-W (i+6)) = max 0 (W (Suc i)-W i)" by (rule result(2))
  show "max 0 (W (i+6)-W (Suc (i+6))) = max 0 (W i-W (Suc i))" by (rule result(3))
qed

text \<open>Individual physical ticks need the low port as well as the
pair-boundary width.  At a shared phase the issued wake fixes the first
two low digits independently of the number of completed wake words.\<close>

lemma five_wake_same_phase_low_port:
  fixes u v us vs :: "nat list" and p k l h g :: nat
  assumes phase: "p < 6"
    and usource: "u = five_wake_issued p k h @ us"
    and vsource: "v = five_wake_issued p l g @ vs"
  shows "reflected_padded_source u 0 = reflected_padded_source v 0 \<and>
    reflected_padded_source u 1 = reflected_padded_source v 1"
  using five_wake_phase_cases[OF phase] usource vsource
  by (elim disjE; simp_all add: five_wake_issued_def five_wake_edge_def
    five_wake_word_def five_wake_A_def five_wake_L_def reflected_padded_source_def)

lemma five_wake_same_phase_first_width:
  fixes u v us vs :: "nat list" and p k l h g :: nat
  assumes udec: "reflected_decimal u" and vdec: "reflected_decimal v"
    and phase: "p < 6"
    and usource: "u = five_wake_issued p k h @ us"
    and vsource: "v = five_wake_issued p l g @ vs"
  shows "int (length (reflected_physical_word 5 u))-int (length u) =
    int (length (reflected_physical_word 5 v))-int (length v)"
proof -
  note ports = five_wake_same_phase_low_port[OF phase usource vsource]
  note port = conjunct1[OF ports] conjunct2[OF ports]
  have uborder: "five_point_border (reflected_padded_source u 0) (reflected_padded_source u 1)"
    using five_wake_issued_border_trim[OF phase usource] by blast
  have vborder: "five_point_border (reflected_padded_source v 0) (reflected_padded_source v 1)"
    using five_wake_issued_border_trim[OF phase vsource] by blast
  have strip: "five_wake_physical_zero_strip u = five_wake_physical_zero_strip v"
    using five_wake_border_zero_strip[OF uborder] five_wake_border_zero_strip[OF vborder]
    by (simp only: port)
  have birth: "five_wake_physical_birth u = five_wake_physical_birth v"
    by (simp only: five_wake_physical_birth_def port)
  note uw = five_wake_physical_width_strip_birth[OF udec uborder]
  note vw = five_wake_physical_width_strip_birth[OF vdec vborder]
  show ?thesis using uw vw strip birth by linarith
qed

lemma five_wake_iterated_pair_decimal:
  assumes "reflected_decimal w"
  shows "reflected_decimal ((five_point_two_word ^^ n) w)"
  using assms by (induction n) (simp_all add: five_point_two_decimal funpow.simps)

corollary five_wake_six_pair_individual_width_effects:
  fixes w suffix :: "nat list" and k T n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and time: "n < T"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    and head: "take (4+2*T) (rev w) =
      take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
  defines "u \<equiv> (five_point_two_word ^^ n) w"
    and "v \<equiv> (five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w)"
  shows "int (length (reflected_physical_word 5 u))-int (length u) =
      int (length (reflected_physical_word 5 v))-int (length v)"
    "int (length (five_point_two_word u))-int (length (reflected_physical_word 5 u)) =
      int (length (five_point_two_word v))-int (length (reflected_physical_word 5 v))"
    "max 0 (int (length (reflected_physical_word 5 u))-int (length u)) =
      max 0 (int (length (reflected_physical_word 5 v))-int (length v))"
    "max 0 (int (length u)-int (length (reflected_physical_word 5 u))) =
      max 0 (int (length v)-int (length (reflected_physical_word 5 v)))"
    "max 0 (int (length (five_point_two_word u))-int (length (reflected_physical_word 5 u))) =
      max 0 (int (length (five_point_two_word v))-int (length (reflected_physical_word 5 v)))"
    "max 0 (int (length (reflected_physical_word 5 u))-int (length (five_point_two_word u))) =
      max 0 (int (length (reflected_physical_word 5 v))-int (length (five_point_two_word v)))"
proof -
  have before: "n \<le> T" and after: "Suc n \<le> T" using time by arith+
  have source_time: "n \<le> 6+T" using before by arith
  note original = five_wake_composite_source_faces[OF dec canonical source source_time]
  obtain us where usource: "u = five_wake_issued (n mod 6) (k+n div 6) (6+T-n) @ us"
    using original(2) by (simp only: u_def; blast)
  note reissued = five_wake_six_pair_head_finite_reissue
    [OF dec canonical source before wwidth vwidth head]
  obtain vs where vsource: "v = five_wake_issued (n mod 6) (Suc k+n div 6) (T-n) @ vs"
    using reissued(3) by (simp only: v_def; blast)
  have phase: "n mod 6 < 6" by simp
  have udec: "reflected_decimal u" using five_wake_iterated_pair_decimal[OF dec, of n]
    by (simp only: u_def)
  have vstart: "reflected_decimal ((five_point_two_word ^^ 6) w)"
    by (rule five_wake_iterated_pair_decimal[OF dec])
  have vdec: "reflected_decimal v" using five_wake_iterated_pair_decimal[OF vstart, of n]
    by (simp only: v_def)
  have first: "int (length (reflected_physical_word 5 u))-int (length u) =
      int (length (reflected_physical_word 5 v))-int (length v)"
    by (rule five_wake_same_phase_first_width[OF udec vdec phase usource vsource])
  note width_before = five_wake_six_pair_width_step[OF dec canonical source before wwidth vwidth head]
  note width_after = five_wake_six_pair_width_step[OF dec canonical source after wwidth vwidth head]
  have power: "(five_point_two_word ^^ (n+6)) w = v"
    by (simp only: v_def funpow_add comp_apply)
  have next_power: "(five_point_two_word ^^ (Suc n+6)) w = five_point_two_word v"
    by (simp only: v_def funpow_add comp_apply funpow.simps)
  have next_u: "(five_point_two_word ^^ Suc n) w = five_point_two_word u"
    by (simp only: u_def funpow.simps comp_apply)
  have pair: "int (length (five_point_two_word u))-int (length u) =
      int (length (five_point_two_word v))-int (length v)"
    using width_before width_after by (simp only: u_def[symmetric] power next_power next_u; linarith)
  have second: "int (length (five_point_two_word u))-int (length (reflected_physical_word 5 u)) =
      int (length (five_point_two_word v))-int (length (reflected_physical_word 5 v))"
    using first pair by linarith
  show "int (length (reflected_physical_word 5 u))-int (length u) =
      int (length (reflected_physical_word 5 v))-int (length v)" by (rule first)
  show "int (length (five_point_two_word u))-int (length (reflected_physical_word 5 u)) =
      int (length (five_point_two_word v))-int (length (reflected_physical_word 5 v))" by (rule second)
  show "max 0 (int (length (reflected_physical_word 5 u))-int (length u)) =
      max 0 (int (length (reflected_physical_word 5 v))-int (length v))" by (simp only: first)
  have first_neg: "int (length u)-int (length (reflected_physical_word 5 u)) =
      int (length v)-int (length (reflected_physical_word 5 v))" using first by linarith
  show "max 0 (int (length u)-int (length (reflected_physical_word 5 u))) =
      max 0 (int (length v)-int (length (reflected_physical_word 5 v)))" by (simp only: first_neg)
  show "max 0 (int (length (five_point_two_word u))-int (length (reflected_physical_word 5 u))) =
      max 0 (int (length (five_point_two_word v))-int (length (reflected_physical_word 5 v)))" by (simp only: second)
  have second_neg: "int (length (reflected_physical_word 5 u))-int (length (five_point_two_word u)) =
      int (length (reflected_physical_word 5 v))-int (length (five_point_two_word v))" using second by linarith
  show "max 0 (int (length (reflected_physical_word 5 u))-int (length (five_point_two_word u))) =
      max 0 (int (length (reflected_physical_word 5 v))-int (length (five_point_two_word v)))" by (simp only: second_neg)
qed

text \<open>The original physical return also carries the ordered high
inlet through every covered later phase.  Its demand shrinks by two cells
per pair; the equality concerns the padded source face, not an unbounded
return or a new physical halo beyond the issued source.\<close>

corollary five_wake_six_pair_ordered_reissues:
  fixes w suffix :: "nat list" and k T n j :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and time: "n \<le> T" and index: "j < 2*(T-n)+2"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    and head: "take (4+2*T) (rev w) =
      take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ n)
        ((five_point_two_word ^^ 6) w)) (int j)"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    "\<exists>tail. (five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w) =
      five_wake_issued (n mod 6) (Suc k+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  note issued = five_wake_six_pair_head_finite_reissue
    [OF dec canonical source time wwidth vwidth head]
  show "five_high_physical_face ((five_point_two_word ^^ n) w) (int j) =
      five_high_physical_face ((five_point_two_word ^^ n)
        ((five_point_two_word ^^ 6) w)) (int j)" by (rule issued(5)[OF index])
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail" by (rule issued(6))
  show "\<exists>tail. (five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w) =
      five_wake_issued (n mod 6) (Suc k+n div 6) (T-n) @ tail" by (rule issued(3))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule issued(4))
qed

definition five_wake_tick_channels :: "nat list \<Rightarrow> int list" where
  "five_wake_tick_channels u = [int (length (reflected_physical_word 5 u))-int (length u),
      int (length (five_point_two_word u))-int (length (reflected_physical_word 5 u)),
      max 0 (int (length (reflected_physical_word 5 u))-int (length u)),
      max 0 (int (length u)-int (length (reflected_physical_word 5 u))),
      max 0 (int (length (five_point_two_word u))-int (length (reflected_physical_word 5 u))),
      max 0 (int (length (reflected_physical_word 5 u))-int (length (five_point_two_word u)))]"

corollary five_wake_funded_ordered_port_response:
  fixes w suffix :: "nat list" and k T n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k (6+T) @ suffix"
    and time: "n < T"
    and wwidth: "4+2*T \<le> length w"
    and vwidth: "4+2*T \<le> length ((five_point_two_word ^^ 6) w)"
    and head: "take (4+2*T) (rev w) =
      take (4+2*T) (rev ((five_point_two_word ^^ 6) w))"
  defines "u \<equiv> (five_point_two_word ^^ n) w"
    and "v \<equiv> (five_point_two_word ^^ n) ((five_point_two_word ^^ 6) w)"
  shows "reflected_padded_source u 0 = reflected_padded_source v 0"
    "reflected_padded_source u 1 = reflected_padded_source v 1"
    "five_high_face_trim (five_high_physical_face u) = five_high_face_trim (five_high_physical_face v)"
    "five_high_face_step (five_high_physical_face u) 0 = five_high_face_step (five_high_physical_face v) 0"
    "five_high_face_step (five_high_physical_face u) 1 = five_high_face_step (five_high_physical_face v) 1"
    "five_wake_tick_channels u = five_wake_tick_channels v"
proof -
  have before: "n \<le> T" using time by arith
  have index: "j < 2*(T-n)+2" if "j < 4" for j :: nat using time that by arith
  have high: "(five_high_physical_face u) (int j) = (five_high_physical_face v) (int j)" if "j < 4" for j :: nat
    using five_wake_six_pair_ordered_reissues(1)
      [OF dec canonical source before index[OF that] wwidth vwidth head]
    by (simp only: u_def v_def)
  have same: "(five_high_physical_face u) x = (five_high_physical_face v) x" if "-2 \<le> x" "x \<le> int (2::nat)+1" for x :: int
  proof (cases "x < 0")
    case True
    then show ?thesis by (simp add: five_high_physical_face_def fringe_cell_def)
  next
    case False
    have nonneg: "0 \<le> x" using False by arith
    have cast: "int (nat x) = x" using nonneg by simp
    have bound: "nat x < 4" using that(2) cast by linarith
    show ?thesis using high[OF bound] nonneg by simp
  qed
  have size: "2 \<le> (2::nat)" by simp
  have low0: "0 \<le> (0::int)" and high0: "(0::int) < int (2::nat)" by simp_all
  have low1: "0 \<le> (1::int)" and high1: "(1::int) < int (2::nat)" by simp_all
  note response0 = five_high_ordered_demand_congruence[OF size same low0 high0]
  note response1 = five_high_ordered_demand_congruence[OF size same low1 high1]
  have zero: "(0::nat) < 4" by simp
  note issued = five_wake_six_pair_ordered_reissues
    [OF dec canonical source before index[OF zero] wwidth vwidth head]
  obtain us where us: "u = five_wake_issued (n mod 6) (k+n div 6) (T-n) @ us"
    using issued(2) by (simp only: u_def; blast)
  obtain vs where vs: "v = five_wake_issued (n mod 6) (Suc k+n div 6) (T-n) @ vs"
    using issued(3) by (simp only: v_def; blast)
  have phase: "n mod 6 < 6" by simp
  note low = five_wake_same_phase_low_port[OF phase us vs]
  show "reflected_padded_source u 0 = reflected_padded_source v 0" by (rule conjunct1[OF low])
  show "reflected_padded_source u 1 = reflected_padded_source v 1" by (rule conjunct2[OF low])
  show "five_high_face_trim (five_high_physical_face u) = five_high_face_trim (five_high_physical_face v)" by (rule response0(1))
  show "five_high_face_step (five_high_physical_face u) 0 = five_high_face_step (five_high_physical_face v) 0" by (rule response0(2))
  show "five_high_face_step (five_high_physical_face u) 1 = five_high_face_step (five_high_physical_face v) 1" by (rule response1(2))
  note effects = five_wake_six_pair_individual_width_effects
    [OF dec canonical source time wwidth vwidth head]
  show "five_wake_tick_channels u = five_wake_tick_channels v"
    by (simp only: five_wake_tick_channels_def u_def v_def effects)
qed

ML \<open>
  val checked = @{thms five_wake_ordered_width_transport five_wake_checked_head_finite_reissue
    five_wake_six_pair_head_finite_reissue five_six_width_quotient_remainder five_wake_six_pair_width_step
    five_wake_six_pair_width_quotient_remainder five_six_pair_effects_periodic
    five_wake_six_pair_effects_periodic five_wake_same_phase_low_port
    five_wake_same_phase_first_width five_wake_iterated_pair_decimal
    five_wake_six_pair_individual_width_effects five_wake_six_pair_ordered_reissues
    five_wake_funded_ordered_port_response};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted ordered wake width transport";
\<close>

end
