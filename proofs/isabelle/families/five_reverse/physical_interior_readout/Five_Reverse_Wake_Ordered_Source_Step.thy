theory Five_Reverse_Wake_Ordered_Source_Step
  imports Five_Reverse_Wake_Reblocked_Frontier
begin

text \<open>This is one source-issued chronological action.  The shared
middle digit connects the two ordered inlets; the trim is computed from the
actual physical high face.  No return of that face is asserted.\<close>

theorem five_wake_ordered_high_source_step:
  fixes w suffix :: "nat list" and k T n :: nat and i :: int
    and current :: "nat list" and H :: "int \<Rightarrow> nat" and u :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n < T"
  defines "current \<equiv> (five_point_two_word ^^ n) w"
    and "H \<equiv> five_high_physical_face current"
    and "u \<equiv> five_high_face_trim H"
  shows "five_high_physical_face ((five_point_two_word ^^ Suc n) w) i =
      5 * (five_stage_digit (H (i+int u-1)) (H (i+int u-2)) mod 2) +
        five_stage_digit (H (i+int u)) (H (i+int u-1)) div 2"
    "int (length ((five_point_two_word ^^ Suc n) w)) = int (length current) + 2 -
      int (five_wake_trim (n mod 6)) - int u"
    "\<exists>tail. (five_point_two_word ^^ Suc n) w =
      five_wake_issued (Suc n mod 6) (k+Suc n div 6) (T-Suc n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat (Suc n) five_wake_clear_effect)"
proof -
  have before: "n \<le> T" and after: "Suc n \<le> T" using time by arith+
  note source_before = five_wake_composite_source_faces[OF dec canonical source before]
  note source_after = five_wake_composite_source_faces[OF dec canonical source after]
  have action: "five_high_physical_face ((five_point_two_word ^^ Suc n) w) = five_high_face_step H"
    using source_before(1) source_after(1)
    by (simp only: H_def current_def funpow.simps comp_apply)
  show "five_high_physical_face ((five_point_two_word ^^ Suc n) w) i =
      5 * (five_stage_digit (H (i+int u-1)) (H (i+int u-2)) mod 2) +
        five_stage_digit (H (i+int u)) (H (i+int u-1)) div 2"
    by (simp only: action five_high_face_step_def Let_def u_def five_point_stencil_stage_join)
  have cut: "(0::int) \<le> 0" by simp
  have same: "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      five_high_physical_face ((five_point_two_word ^^ n) w) (j+0)"
    if "(0::int) \<le> j" for j by simp
  note width = five_wake_source_reblocked_frontier(5)
    [where H="five_high_physical_face ((five_point_two_word ^^ n) w)" and cut=0 and d=0 and n=n,
      OF dec canonical source time cut same]
  show "int (length ((five_point_two_word ^^ Suc n) w)) = int (length current) + 2 -
      int (five_wake_trim (n mod 6)) - int u"
    using width by (simp only: current_def H_def u_def funpow.simps comp_apply)
  show "\<exists>tail. (five_point_two_word ^^ Suc n) w =
      five_wake_issued (Suc n mod 6) (k+Suc n div 6) (T-Suc n) @ tail"
    by (rule source_after(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat (Suc n) five_wake_clear_effect)"
    by (rule source_after(3))
qed

text \<open>At this normalized head, the trim consumes two positions.
The next head therefore needs the fourth physical input digit.  The two
parities select different ordered output digits even when the first three
input digits agree; a three-digit head cannot authorize the next seam.\<close>

theorem five_wake_high_head_needs_fourth_parity:
  fixes w suffix :: "nat list" and k T n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n < T"
  defines "H \<equiv> five_high_physical_face ((five_point_two_word ^^ n) w)"
  assumes head0: "H 0 = 2" and head1: "H 1 = 0" and head2: "H 2 = 2"
  shows "five_high_face_trim H = 2"
    "five_high_physical_face ((five_point_two_word ^^ Suc n) w) 0 = 5"
    "H 3 mod 2 = 0 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ Suc n) w) 1 = 0"
    "H 3 mod 2 = 1 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ Suc n) w) 1 = 3"
proof -
  have before: "n \<le> T" and after: "Suc n \<le> T" using time by arith+
  note a = five_wake_composite_source_faces[OF dec canonical source before]
  note b = five_wake_composite_source_faces[OF dec canonical source after]
  have action: "five_high_physical_face ((five_point_two_word ^^ Suc n) w) = five_high_face_step H"
    using a(1) b(1) by (simp only: H_def funpow.simps comp_apply)
  have trim: "five_high_face_trim H = 2"
    by (simp add: five_high_face_trim_def five_point_trim_def head0 head1)
  show "five_high_face_trim H = 2" by (rule trim)
  show "five_high_physical_face ((five_point_two_word ^^ Suc n) w) 0 = 5"
    by (subst action) (simp add: five_high_face_step_def five_point_stencil_def trim head0 head1 head2)
  show "H 3 mod 2 = 0 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ Suc n) w) 1 = 0"
    by (subst action) (simp add: five_high_face_step_def five_point_stencil_def trim head0 head1 head2)
  show "H 3 mod 2 = 1 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ Suc n) w) 1 = 3"
    by (subst action) (simp add: five_high_face_step_def five_point_stencil_def trim head0 head1 head2)
qed

text \<open>Both ordered stage inlets are read from the same source face.
Two extra cells cover every possible trim, including the exposed fourth
parity when the current head selects trim two.  This is a finite-demand
congruence, not an assertion that an issued head returns.\<close>

lemma five_high_ordered_demand_congruence:
  fixes H K :: "int \<Rightarrow> nat" and m :: nat and j :: int
  assumes size: "2 \<le> m"
    and same: "\<And>x. -2 \<le> x \<Longrightarrow> x \<le> int m + 1 \<Longrightarrow> H x = K x"
    and low: "0 \<le> j" and high: "j < int m"
  shows "five_high_face_trim H = five_high_face_trim K"
    "five_high_face_step H j = five_high_face_step K j"
proof -
  have h0: "H 0 = K 0" by (rule same) (use size in auto)
  have h1: "H 1 = K 1" by (rule same) (use size in auto)
  have trim: "five_high_face_trim H = five_high_face_trim K"
    by (simp only: five_high_face_trim_def h0 h1)
  have bound: "five_high_face_trim H \<le> 2"
    by (simp add: five_high_face_trim_def five_point_trim_def)
  let ?u = "int (five_high_face_trim H)"
  have e0: "H (j+?u) = K (j+?u)"
    by (rule same) (use low high bound in linarith)+
  have e1: "H (j+?u-1) = K (j+?u-1)"
    by (rule same) (use low high bound in linarith)+
  have e2: "H (j+?u-2) = K (j+?u-2)"
    by (rule same) (use low high bound in linarith)+
  show "five_high_face_trim H = five_high_face_trim K" by (rule trim)
  show "five_high_face_step H j = five_high_face_step K j"
    by (simp only: five_high_face_step_def Let_def trim[symmetric] e0 e1 e2)
qed

corollary five_wake_source_ordered_demand:
  fixes w v ws vs :: "nat list" and k l T n m :: nat and j :: int
  assumes wdec: "reflected_decimal w" and wcanon: "reflected_trim_high w = w"
    and wsource: "w = five_wake_issued 0 k T @ ws"
    and vdec: "reflected_decimal v" and vcanon: "reflected_trim_high v = v"
    and vsource: "v = five_wake_issued 0 l T @ vs"
    and time: "n < T" and size: "2 \<le> m"
    and same: "\<And>x. -2 \<le> x \<Longrightarrow> x \<le> int m+1 \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ n) w) x =
      five_high_physical_face ((five_point_two_word ^^ n) v) x"
    and low: "0 \<le> j" and high: "j < int m"
  shows "five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ n) w)) =
      five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ n) v))"
    "five_high_physical_face ((five_point_two_word ^^ Suc n) w) j =
      five_high_physical_face ((five_point_two_word ^^ Suc n) v) j"
    "\<exists>tail. (five_point_two_word ^^ Suc n) w =
      five_wake_issued (Suc n mod 6) (k+Suc n div 6) (T-Suc n) @ tail"
    "\<exists>tail. (five_point_two_word ^^ Suc n) v =
      five_wake_issued (Suc n mod 6) (l+Suc n div 6) (T-Suc n) @ tail"
proof -
  have before: "n \<le> T" and after: "Suc n \<le> T" using time by arith+
  note wb = five_wake_composite_source_faces[OF wdec wcanon wsource before]
  note wa = five_wake_composite_source_faces[OF wdec wcanon wsource after]
  note vb = five_wake_composite_source_faces[OF vdec vcanon vsource before]
  note va = five_wake_composite_source_faces[OF vdec vcanon vsource after]
  note step = five_high_ordered_demand_congruence[OF size same low high]
  show "five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ n) w)) =
      five_high_face_trim (five_high_physical_face ((five_point_two_word ^^ n) v))"
    by (rule step(1))
  show "five_high_physical_face ((five_point_two_word ^^ Suc n) w) j =
      five_high_physical_face ((five_point_two_word ^^ Suc n) v) j"
    using wb(1) wa(1) vb(1) va(1) step(2) by (simp only: funpow.simps comp_apply)
  show "\<exists>tail. (five_point_two_word ^^ Suc n) w =
      five_wake_issued (Suc n mod 6) (k+Suc n div 6) (T-Suc n) @ tail" by (rule wa(2))
  show "\<exists>tail. (five_point_two_word ^^ Suc n) v =
      five_wake_issued (Suc n mod 6) (l+Suc n div 6) (T-Suc n) @ tail" by (rule va(2))
qed

ML \<open>
  val checked = @{thms five_wake_ordered_high_source_step five_wake_high_head_needs_fourth_parity
    five_high_ordered_demand_congruence five_wake_source_ordered_demand};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted ordered wake source step";
\<close>

end
