theory Five_Reverse_Wake_Reblocked_Frontier
  imports Five_Reverse_Wake_High_Reissue
begin

text \<open>The finite boundary is not translated.  Only the authenticated
interior tail is reblocked; the two ordered inlet cells are retained at the
cut and the physical high-face trim selects the receiving coordinate.\<close>

lemma five_high_reblocked_frontier:
  fixes H K :: "int \<Rightarrow> nat" and cut d :: int
  assumes tail: "\<And>j. cut \<le> j \<Longrightarrow> K j = H (j+d)"
  shows "five_high_face_step K (cut+2-int (five_high_face_trim K)) =
    5 * (five_stage_digit (H (cut+1+d)) (H (cut+d)) mod 2) +
      five_stage_digit (H (cut+2+d)) (H (cut+1+d)) div 2"
proof -
  have first: "K cut = H (cut+d)" by (rule tail) simp
  have second: "K (cut+1) = H (cut+1+d)" by (rule tail) simp
  have third: "K (cut+2) = H (cut+2+d)" by (rule tail) simp
  have a: "cut+2-int (five_high_face_trim K)+int (five_high_face_trim K) = cut+2" by linarith
  have b: "cut+2-1 = cut+1" by linarith
  have c: "cut+2-2 = cut" by linarith
  show ?thesis
    by (simp only: five_high_face_step_def Let_def a b c first second third five_point_stencil_stage_join)
qed

lemma five_high_reblocked_successor:
  fixes H K :: "int \<Rightarrow> nat" and cut d j :: int
  assumes tail: "\<And>x. cut \<le> x \<Longrightarrow> K x = H (x+d)"
    and bound: "cut+2-int (five_high_face_trim K) \<le> j"
  shows "five_high_face_step K j =
    five_high_face_step H (j+d+int (five_high_face_trim K)-int (five_high_face_trim H))"
proof -
  let ?k = "int (five_high_face_trim K)"
  let ?h = "int (five_high_face_trim H)"
  have b0: "cut \<le> j+?k" using bound by linarith
  have b1: "cut \<le> j+?k-1" using bound by linarith
  have b2: "cut \<le> j+?k-2" using bound by linarith
  note e0 = tail[OF b0]
  note e1 = tail[OF b1]
  note e2 = tail[OF b2]
  have p0: "j+d+?k-?h+?h = j+?k+d" by linarith
  have p1: "j+?k+d-1 = j+?k-1+d" by linarith
  have p2: "j+?k+d-2 = j+?k-2+d" by linarith
  show ?thesis
    by (simp only: five_high_face_step_def Let_def p0 p1 p2 e0 e1 e2)
qed

definition five_high_trim_sum :: "(int \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> int" where
  "five_high_trim_sum F n =
    (\<Sum>i<n. int (five_high_face_trim ((five_high_face_step ^^ i) F)))"

lemma five_high_trim_sum_Suc:
  "five_high_trim_sum F (Suc n) = five_high_trim_sum F n +
    int (five_high_face_trim ((five_high_face_step ^^ n) F))"
  by (simp only: five_high_trim_sum_def sum.lessThan_Suc)

text \<open>Each composition advances the cut by the nominal two positions
less the actual trim.  Its offset records the difference between both
accumulated trims; no periodic or stationary return is assumed.\<close>

theorem five_high_reblocked_composition:
  fixes H K :: "int \<Rightarrow> nat" and cut d j :: int
  assumes tail: "\<And>x. cut \<le> x \<Longrightarrow> K x = H (x+d)"
    and bound: "cut + 2*int n - five_high_trim_sum K n \<le> j"
  shows "(five_high_face_step ^^ n) K j =
    (five_high_face_step ^^ n) H
      (j+d+five_high_trim_sum K n-five_high_trim_sum H n)"
  using bound
proof (induction n arbitrary: j)
  case 0
  then show ?case using tail[of j] by (simp add: five_high_trim_sum_def)
next
  case (Suc n)
  let ?Kn = "(five_high_face_step ^^ n) K"
  let ?Hn = "(five_high_face_step ^^ n) H"
  let ?cut = "cut + 2*int n - five_high_trim_sum K n"
  let ?d = "d + five_high_trim_sum K n - five_high_trim_sum H n"
  have previous: "?Kn x = ?Hn (x+?d)" if "?cut \<le> x" for x
  proof -
    have index: "x+d+five_high_trim_sum K n-five_high_trim_sum H n = x+?d" by linarith
    show ?thesis using Suc.IH[OF that] by (simp only: index)
  qed
  have move_cut: "a + 2 * (1 + b) - (c + t) = a + 2*b - c + 2 - t"
    for a b c t :: int by (simp add: algebra_simps)
  have next_bound: "?cut+2-int (five_high_face_trim ?Kn) \<le> j"
    using Suc.prems by (simp only: five_high_trim_sum_Suc of_nat_Suc move_cut)
  note successor = five_high_reblocked_successor[OF previous next_bound]
  have offset: "j+?d+int (five_high_face_trim ?Kn)-int (five_high_face_trim ?Hn) =
      j+d+five_high_trim_sum K (Suc n)-five_high_trim_sum H (Suc n)"
    by (simp only: five_high_trim_sum_Suc; linarith)
  show ?case using successor
    by (simp only: funpow.simps comp_apply offset)
qed

text \<open>The tail relation below must be issued from the actual source;
it is deliberately not inferred from matching boundary digits.  Once it is
available, the result joins the ordered inlet cells and output to the
physical high action, its signed width update, and the low wake guard.\<close>

theorem five_wake_source_reblocked_frontier:
  fixes w suffix :: "nat list" and H :: "int \<Rightarrow> nat"
    and k T n :: nat and cut d :: int
    and current :: "nat list" and K :: "int \<Rightarrow> nat" and u :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n < T"
    and cut: "0 \<le> cut"
    and tail: "\<And>j. cut \<le> j \<Longrightarrow>
      five_high_physical_face ((five_point_two_word ^^ n) w) j = H (j+d)"
  defines "current \<equiv> (five_point_two_word ^^ n) w"
    and "K \<equiv> five_high_physical_face current"
    and "u \<equiv> five_high_face_trim K"
  shows "K cut = H (cut+d)"
    "K (cut+1) = H (cut+1+d)"
    "0 \<le> cut+2-int u"
    "five_high_physical_face (five_point_two_word current) (cut+2-int u) =
      5 * (five_stage_digit (H (cut+1+d)) (H (cut+d)) mod 2) +
        five_stage_digit (H (cut+2+d)) (H (cut+1+d)) div 2"
    "int (length (five_point_two_word current)) = int (length current) + 2 -
      int (five_wake_trim (n mod 6)) - int u"
    "\<exists>rest. (five_point_two_word ^^ Suc n) w =
      five_wake_issued (Suc n mod 6) (k+Suc n div 6) (T-Suc n) @ rest"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat (Suc n) five_wake_clear_effect)"
proof -
  have bound: "Suc n \<le> T" using time by arith
  note issued = five_wake_composite_source_faces[OF dec canonical source bound]
  have source_phase: "(0::nat) < 6" by simp
  have initial_border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF source_phase source] by blast
  have initial_image: "five_point_image (decimal_lsd_value w)"
    by (rule five_wake_border_image[OF dec initial_border])
  have pair_power: "five_point_two_word = (reflected_physical_word 5 ^^ 2)"
    by (rule ext) (simp add: five_point_two_word_def numeral_eq_Suc funpow.simps comp_apply)
  have current_power: "current = (reflected_physical_word 5 ^^ (2*n)) w"
    unfolding current_def by (simp only: pair_power funpow_mult)
  note path = fringe_path_image[OF dec canonical initial_image, of "2*n"]
  have current_dec: "reflected_decimal current"
    unfolding current_power using path by blast
  have current_canonical: "reflected_trim_high current = current"
    unfolding current_power using path by blast
  have current_image: "five_point_image (decimal_lsd_value current)"
    unfolding current_power using path by blast
  have current_border: "five_point_border (reflected_padded_source current 0) (reflected_padded_source current 1)"
    by (rule fringe_image_border[OF current_dec current_image])
  have actual: "five_high_physical_face (five_point_two_word current) = five_high_face_step K"
    using five_high_face_step_physical[OF current_dec current_canonical current_border]
    by (simp only: K_def)
  have K_tail: "K j = H (j+d)" if "cut \<le> j" for j :: int
    using tail[OF that] by (simp only: K_def current_def)
  show "K cut = H (cut+d)" by (rule K_tail) simp
  show "K (cut+1) = H (cut+1+d)" by (rule K_tail) simp
  have trim_bound: "u \<le> 2" by (simp add: u_def five_high_face_trim_def five_point_trim_def)
  show "0 \<le> cut+2-int u" using cut trim_bound by linarith
  have frontier: "five_high_face_step K (cut+2-int u) =
      5 * (five_stage_digit (H (cut+1+d)) (H (cut+d)) mod 2) +
        five_stage_digit (H (cut+2+d)) (H (cut+1+d)) div 2"
    using five_high_reblocked_frontier[where K=K and H=H and d=d and cut=cut, OF K_tail] by (simp only: u_def)
  show "five_high_physical_face (five_point_two_word current) (cut+2-int u) =
      5 * (five_stage_digit (H (cut+1+d)) (H (cut+d)) mod 2) +
        five_stage_digit (H (cut+2+d)) (H (cut+1+d)) div 2"
    using frontier by (simp only: actual)
  have trim: "five_point_trim (reflected_padded_source (reflected_physical_word 5 current) 0)
      (reflected_padded_source (reflected_physical_word 5 current) 1) = u"
    using five_physical_high_face_action(2)[OF current_dec current_canonical current_border]
    by (simp only: u_def K_def five_high_face_trim_def five_high_physical_face_def)
  have jpos: "0 < (2::nat)" by simp
  have jcut: "2 \<le> 2 + five_wake_trim ((0+n) mod 6)" by simp
  note faces = five_wake_physical_ordered_faces[where p=0 and k=k and T=T and w=w and t=n and j=2,
      OF source_phase dec canonical source time jpos jcut]
  note source_trim = trim[unfolded current_def]
  show "int (length (five_point_two_word current)) = int (length current) + 2 -
      int (five_wake_trim (n mod 6)) - int u"
    using faces(5) by (simp only: current_def add_0_left source_trim)
  show "\<exists>rest. (five_point_two_word ^^ Suc n) w =
      five_wake_issued (Suc n mod 6) (k+Suc n div 6) (T-Suc n) @ rest"
    by (rule issued(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat (Suc n) five_wake_clear_effect)"
    by (rule issued(3))
qed

theorem five_wake_reblocked_physical_transport:
  fixes w suffix :: "nat list" and H :: "int \<Rightarrow> nat"
    and k T n :: nat and cut d j :: int
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n \<le> T"
    and initial: "\<And>x. cut \<le> x \<Longrightarrow> five_high_physical_face w x = H (x+d)"
    and bound: "cut + 2*int n - five_high_trim_sum (five_high_physical_face w) n \<le> j"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      (five_high_face_step ^^ n) H
        (j+d+five_high_trim_sum (five_high_physical_face w) n-five_high_trim_sum H n)"
    "\<exists>rest. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ rest"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  note source_faces = five_wake_composite_source_faces[OF dec canonical source time]
  note transported = five_high_reblocked_composition[where K="five_high_physical_face w" and H=H and d=d and cut=cut and n=n and j=j, OF initial bound]
  show "five_high_physical_face ((five_point_two_word ^^ n) w) j =
      (five_high_face_step ^^ n) H
        (j+d+five_high_trim_sum (five_high_physical_face w) n-five_high_trim_sum H n)"
    using source_faces(1) transported by simp
  show "\<exists>rest. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ rest"
    by (rule source_faces(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule source_faces(3))
qed

theorem five_wake_physical_accumulated_width:
  fixes w suffix :: "nat list" and k T n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n \<le> T"
  shows "int (length ((five_point_two_word ^^ n) w)) =
    int (length w) + 2*int n - (\<Sum>i<n. int (five_wake_trim (i mod 6))) -
      five_high_trim_sum (five_high_physical_face w) n"
  using time
proof (induction n)
  case 0
  then show ?case by (simp add: five_high_trim_sum_def)
next
  case (Suc n)
  have before: "n \<le> T" and active: "n < T" using Suc.prems by arith+
  let ?current = "(five_point_two_word ^^ n) w"
  let ?face = "five_high_physical_face ?current"
  have zero: "(0::int) \<le> 0" by simp
  have identical: "?face x = ?face (x+0)" if "(0::int) \<le> x" for x
    by simp
  note width = five_wake_source_reblocked_frontier(5)
    [where H="?face" and cut=0 and d=0 and n=n, OF dec canonical source active zero identical]
  note face = five_wake_composite_source_faces(1)[OF dec canonical source before]
  have high: "five_high_face_trim ?face =
      five_high_face_trim ((five_high_face_step ^^ n) (five_high_physical_face w))"
    using face by simp
  show ?case using Suc.IH[OF before] width
    by (simp only: funpow.simps comp_apply sum.lessThan_Suc five_high_trim_sum_Suc
        of_nat_Suc high distrib_left mult_1_right; linarith)
qed

ML \<open>
  val checked = @{thms five_high_reblocked_frontier five_high_reblocked_successor
    five_high_reblocked_composition five_wake_source_reblocked_frontier
    five_wake_reblocked_physical_transport five_wake_physical_accumulated_width};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted wake reblocked frontier";
\<close>

end
