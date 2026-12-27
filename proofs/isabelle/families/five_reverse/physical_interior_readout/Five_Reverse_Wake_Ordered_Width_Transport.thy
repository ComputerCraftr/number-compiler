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

ML \<open>
  val checked = @{thms five_wake_ordered_width_transport};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted ordered wake width transport";
\<close>

end
