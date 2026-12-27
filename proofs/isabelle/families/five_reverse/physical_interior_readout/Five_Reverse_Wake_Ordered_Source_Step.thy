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

ML \<open>
  val checked = @{thms five_wake_ordered_high_source_step};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted ordered wake source step";
\<close>

end
