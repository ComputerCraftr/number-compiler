theory Five_Reverse_Wake_Periodic_Interior
  imports Five_Reverse_Wake_Reblocked_Frontier
begin

text \<open>The two unchecked seams contract the usable periodic interior at each step.
The result makes no claim about a temporal return.\<close>

lemma five_high_periodic_slice_step:
  fixes H :: "int \<Rightarrow> nat" and L R p j :: int
  assumes periodic: "\<And>x. L \<le> x \<Longrightarrow> x+p < R \<Longrightarrow> H x = H (x+p)"
    and low: "L+2-int (five_high_face_trim H) \<le> j"
    and high: "j+p < R-int (five_high_face_trim H)"
  shows "five_high_face_step H j = five_high_face_step H (j+p)"
proof -
  let ?u = "int (five_high_face_trim H)"
  have l0: "L \<le> j+?u" and l1: "L \<le> j+?u-1" and l2: "L \<le> j+?u-2"
    using low by linarith+
  have r0: "j+?u+p < R" and r1: "j+?u-1+p < R" and r2: "j+?u-2+p < R"
    using high by linarith+
  note e0 = periodic[OF l0 r0] and e1 = periodic[OF l1 r1] and e2 = periodic[OF l2 r2]
  have a0: "j+p+?u = j+?u+p" by linarith
  have a1: "j+?u+p-1 = j+?u-1+p" by linarith
  have a2: "j+?u+p-2 = j+?u-2+p" by linarith
  show ?thesis
    by (simp only: five_high_face_step_def Let_def a0 a1 a2 e0 e1 e2)
qed

lemma five_high_trim_sum_bounds:
  "0 \<le> five_high_trim_sum H n \<and> five_high_trim_sum H n \<le> 2*int n"
proof -
  have one: "int (five_high_face_trim ((five_high_face_step ^^ i) H)) \<le> 2" for i
    by (simp add: five_high_face_trim_def five_point_trim_def)
  have lower: "0 \<le> five_high_trim_sum H n"
    unfolding five_high_trim_sum_def by (rule sum_nonneg) simp
  have upper: "five_high_trim_sum H n \<le> (\<Sum>i<n. (2::int))"
    unfolding five_high_trim_sum_def by (rule sum_mono) (rule one)
  show ?thesis using lower upper by simp
qed

theorem five_high_periodic_slice_composition:
  fixes H :: "int \<Rightarrow> nat" and L R p j :: int and n :: nat
  assumes periodic: "\<And>x. L \<le> x \<Longrightarrow> x+p < R \<Longrightarrow> H x = H (x+p)"
    and low: "L+2*int n-five_high_trim_sum H n \<le> j"
    and high: "j+p < R-five_high_trim_sum H n"
  shows "(five_high_face_step ^^ n) H j = (five_high_face_step ^^ n) H (j+p)"
  using low high
proof (induction n arbitrary: j)
  case 0
  then show ?case using periodic[of j] by (simp add: five_high_trim_sum_def)
next
  case (Suc n)
  let ?H = "(five_high_face_step ^^ n) H"
  let ?L = "L+2*int n-five_high_trim_sum H n"
  let ?R = "R-five_high_trim_sum H n"
  have previous: "?H x = ?H (x+p)" if "?L \<le> x" "x+p < ?R" for x
    by (rule Suc.IH[OF that])
  have move_cut: "a + 2 * (1 + b) - (c + t) = a + 2*b - c + 2 - t"
    for a b c t :: int by (simp add: algebra_simps)
  have move_end: "a - (b+c) = a - b - c" for a b c :: int by simp
  have lower: "?L+2-int (five_high_face_trim ?H) \<le> j"
    using Suc.prems(1) by (simp only: five_high_trim_sum_Suc of_nat_Suc move_cut)
  have upper: "j+p < ?R-int (five_high_face_trim ?H)"
    using Suc.prems(2) by (simp only: five_high_trim_sum_Suc move_end)
  note advanced = five_high_periodic_slice_step[OF previous lower upper]
  show ?case using advanced by (simp only: funpow.simps comp_apply)
qed

theorem five_wake_source_periodic_interior:
  fixes w suffix :: "nat list" and k T n :: nat and L R p j :: int
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n \<le> T"
    and periodic: "\<And>x. L \<le> x \<Longrightarrow> x+p < R \<Longrightarrow>
      five_high_physical_face w x = five_high_physical_face w (x+p)"
    and low: "L+2*int n \<le> j" and high: "j+p+2*int n < R"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      five_high_physical_face ((five_point_two_word ^^ n) w) (j+p)"
    "int (length ((five_point_two_word ^^ n) w)) = int (length w) + 2*int n -
      (\<Sum>i<n. int (five_wake_trim (i mod 6))) - five_high_trim_sum (five_high_physical_face w) n"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  let ?H = "five_high_physical_face w"
  note bounds = five_high_trim_sum_bounds[of ?H n]
  have lower: "L+2*int n-five_high_trim_sum ?H n \<le> j" using low bounds by linarith
  have upper: "j+p < R-five_high_trim_sum ?H n" using high bounds by linarith
  note same = five_high_periodic_slice_composition[OF periodic lower upper]
  note issued = five_wake_composite_source_faces[OF dec canonical source time]
  show "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      five_high_physical_face ((five_point_two_word ^^ n) w) (j+p)"
    using issued(1) same by simp
  show "int (length ((five_point_two_word ^^ n) w)) = int (length w) + 2*int n -
      (\<Sum>i<n. int (five_wake_trim (i mod 6))) - five_high_trim_sum (five_high_physical_face w) n"
    by (rule five_wake_physical_accumulated_width[OF dec canonical source time])
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    by (rule issued(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule issued(3))
qed

ML \<open>
  val checked = @{thms five_high_periodic_slice_step five_high_trim_sum_bounds
    five_high_periodic_slice_composition five_wake_source_periodic_interior};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted finite wake periodic interior";
\<close>

end
