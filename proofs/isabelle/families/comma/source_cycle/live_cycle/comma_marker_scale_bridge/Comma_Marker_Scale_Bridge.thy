theory Comma_Marker_Scale_Bridge
  imports Comma_Normalized_Marker.Comma_Normalized_Marker
    Comma_Same_Scale_No_Merge.Comma_Same_Scale_No_Merge
begin

lemma comma_marker_boundary_rendering:
  assumes "2 \<le> a"
  shows "comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a phase)) =
    (if north then a*10^p-1 else a*10^p)"
  using assms by (cases north) (simp_all add: comma_chart_value_def)

lemma comma_marker_boundary_separated:
  fixes a x :: nat
  assumes large: "100000 \<le> (10::nat)^p" and a: "2 \<le> a" and x: "x \<le> 90"
  shows "10^p+x < a*10^p-1"
proof -
  have "2*10^p \<le> a*10^p" by (rule mult_le_mono1[OF a])
  then show ?thesis using large x by arith
qed

lemma comma_marker_boundary_window:
  assumes a: "2 \<le> a"
  shows "a*10^p-1 \<le> comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a phase))"
    "comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a phase)) \<le> a*10^p"
  unfolding comma_marker_boundary_rendering[OF a] by (cases north; simp)+

lemma comma_marker_distinct_digit_windows:
  fixes a b :: nat
  assumes a: "a < b" and scale: "1 < (10::nat)^p"
  shows "a*10^p < b*10^p-1"
proof -
  have "a+1 \<le> b" using a by arith
  then have "(a+1)*10^p \<le> b*10^p" by (rule mult_le_mono1)
  then show ?thesis unfolding add_mult_distrib using scale by arith
qed

lemma comma_marker_same_scale_physical:
  assumes marker: "marker \<in> comma_marker_carrier" and exponent: "5 \<le> p"
  shows "comma_same_scale_marker (10^p) (comma_chart_value p (comma_marker_source marker))"
proof (cases marker)
  case (Comma_Marker_Entry x phase)
  have x: "x \<le> 90" "x < 10*((x+9) mod 10)+1"
    using marker Comma_Marker_Entry by (auto simp: comma_marker_carrier_def comma_marker_seam_def)
  have parent: "comma_parent (10^p+x) < 10^p"
    using comma_decade_entry_parent_below_scale[of p x] exponent x by simp
  show ?thesis using parent Comma_Marker_Entry
    by (simp add: comma_same_scale_marker_def comma_chart_value_def)
next
  case (Comma_Marker_Boundary north a phase)
  have a: "2 \<le> a" "a \<le> 9"
    using marker Comma_Marker_Boundary by (auto simp: comma_marker_carrier_def)
  let ?boundary = "a * 10^p"
  let ?fork = "?boundary - 100 + 9*a"
  have fork: "comma_child ?fork (?boundary-1)" "comma_child ?fork ?boundary"
    "?boundary-1 \<noteq> ?boundary"
    using comma_boundary_fork_parent[of p a] exponent a by simp_all
  have large: "100000 \<le> (10::nat)^p"
    using power_increasing[OF exponent, of "10::nat"] by simp
  have "10^p+0 < ?boundary-1"
    by (rule comma_marker_boundary_separated[OF large a(1)]) simp
  then have scale: "10^p \<le> ?boundary-1" "10^p \<le> ?boundary" by arith+
  have north_choice: "\<exists>source other. comma_child source (?boundary-1) \<and>
      comma_child source other \<and> ?boundary-1 \<noteq> other"
    by (rule exI[where x="?fork"], rule exI[where x="?boundary"], intro conjI)
      (rule fork(1), rule fork(2), rule fork(3))
  have different: "?boundary \<noteq> ?boundary-1" using fork(3) by simp
  have zero_choice: "\<exists>source other. comma_child source ?boundary \<and>
      comma_child source other \<and> ?boundary \<noteq> other"
    by (rule exI[where x="?fork"], rule exI[where x="?boundary-1"], intro conjI)
      (rule fork(2), rule fork(1), rule different)
  have north_marker: "comma_same_scale_marker (10^p) (?boundary-1)"
    unfolding comma_same_scale_marker_def by (intro conjI disjI2) (rule scale(1), rule north_choice)
  have zero_marker: "comma_same_scale_marker (10^p) ?boundary"
    unfolding comma_same_scale_marker_def by (intro conjI disjI2) (rule scale(2), rule zero_choice)
  show ?thesis unfolding Comma_Marker_Boundary comma_marker_boundary_rendering[OF a(1)]
    using north_marker zero_marker by simp
qed

theorem comma_marker_same_scale_no_merge:
  assumes left: "left \<in> comma_marker_carrier" and right: "right \<in> comma_marker_carrier"
    and exponent: "5 \<le> p"
    and first: "comma_unique_literal_path n (comma_chart_value p (comma_marker_source left)) target"
    and second: "comma_unique_literal_path m (comma_chart_value p (comma_marker_source right)) target"
  shows "n = m \<and> comma_chart_value p (comma_marker_source left) =
    comma_chart_value p (comma_marker_source right)"
  by (rule comma_same_scale_unique_paths_do_not_merge[OF first second
      comma_marker_same_scale_physical[OF left exponent]
      comma_marker_same_scale_physical[OF right exponent]])


theorem comma_marker_rendering_injective:
  assumes left: "left \<in> comma_marker_carrier" and right: "right \<in> comma_marker_carrier"
    and exponent: "5 \<le> p" and phase: "comma_marker_phase left = comma_marker_phase right"
    and equal_rendering: "comma_chart_value p (comma_marker_source left) = comma_chart_value p (comma_marker_source right)"
  shows "left = right"
proof -
  have large: "100000 \<le> (10::nat)^p"
    using power_increasing[OF exponent, of "10::nat"] by simp
  show ?thesis
  proof (cases left)
    case (Comma_Marker_Entry x r)
    note L = Comma_Marker_Entry
    have x: "x \<le> 90" using left L by (auto simp: comma_marker_carrier_def comma_marker_seam_def)
    show ?thesis
    proof (cases right)
      case (Comma_Marker_Entry y s)
      with L equal_rendering phase show ?thesis by (simp add: comma_chart_value_def)
    next
      case (Comma_Marker_Boundary north a s)
      have bounds: "2 \<le> a" "a \<le> 9" using right Comma_Marker_Boundary
        by (auto simp: comma_marker_carrier_def)
      have gap: "10^p+x < a*10^p-1" by (rule comma_marker_boundary_separated[OF large bounds(1) x])
      have lower: "a*10^p-1 \<le> comma_chart_value p
          (comma_marker_source (Comma_Marker_Boundary north a s))"
        by (rule comma_marker_boundary_window(1)[OF bounds(1)])
      have "comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a s)) = 10^p+x"
        using equal_rendering unfolding L Comma_Marker_Boundary by (simp add: comma_chart_value_def)
      with gap lower show ?thesis by arith
    qed
  next
    case (Comma_Marker_Boundary north a r)
    note L = Comma_Marker_Boundary
    have a: "2 \<le> a" "a \<le> 9" using left L by (auto simp: comma_marker_carrier_def)
    show ?thesis
    proof (cases right)
      case (Comma_Marker_Entry y s)
      have y: "y \<le> 90" using right Comma_Marker_Entry
        by (auto simp: comma_marker_carrier_def comma_marker_seam_def)
      have gap: "10^p+y < a*10^p-1" by (rule comma_marker_boundary_separated[OF large a(1) y])
      have lower: "a*10^p-1 \<le> comma_chart_value p
          (comma_marker_source (Comma_Marker_Boundary north a r))"
        by (rule comma_marker_boundary_window(1)[OF a(1)])
      have "comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a r)) = 10^p+y"
        using equal_rendering unfolding L Comma_Marker_Entry by (simp add: comma_chart_value_def)
      with gap lower show ?thesis by arith
    next
      case (Comma_Marker_Boundary other b s)
      have b: "2 \<le> b" "b \<le> 9" using right Comma_Marker_Boundary
        by (auto simp: comma_marker_carrier_def)
      have equal: "comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a r)) =
        comma_chart_value p (comma_marker_source (Comma_Marker_Boundary other b s))"
        using equal_rendering unfolding L Comma_Marker_Boundary .
      have scale: "1 < (10::nat)^p" using large by arith
      have left_window: "a*10^p-1 \<le> comma_chart_value p
            (comma_marker_source (Comma_Marker_Boundary north a r))"
        "comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a r)) \<le> a*10^p"
        by (rule comma_marker_boundary_window[OF a(1)])+
      have right_window: "b*10^p-1 \<le> comma_chart_value p
            (comma_marker_source (Comma_Marker_Boundary other b s))"
        "comma_chart_value p (comma_marker_source (Comma_Marker_Boundary other b s)) \<le> b*10^p"
        by (rule comma_marker_boundary_window[OF b(1)])+
      have digit: "a = b"
      proof (rule ccontr)
        assume "a \<noteq> b"
        then consider (left_lower) "a < b" | (right_lower) "b < a" by arith
        then show False
        proof cases
          case left_lower
          have "a*10^p < b*10^p-1"
            by (rule comma_marker_distinct_digit_windows[OF left_lower scale])
          with left_window(2) right_window(1) equal show False by arith
        next
          case right_lower
          have "b*10^p < a*10^p-1"
            by (rule comma_marker_distinct_digit_windows[OF right_lower scale])
          with right_window(2) left_window(1) equal show False by arith
        qed
      qed
      have different: "b*10^p-1 \<noteq> b*10^p"
        using comma_boundary_fork_parent(3)[of p b] exponent b by simp
      have flags: "north = other"
        using equal different unfolding comma_marker_boundary_rendering[OF a(1)]
          comma_marker_boundary_rendering[OF b(1)] digit by (cases north; cases other; simp; blast)
      show ?thesis using L Comma_Marker_Boundary phase digit flags by simp
    qed
  qed
qed


theorem comma_marker_same_scale_paths_injective:
  assumes left: "left \<in> comma_marker_carrier" and right: "right \<in> comma_marker_carrier"
    and exponent: "5 \<le> p" and phase: "comma_marker_phase left = comma_marker_phase right"
    and first: "comma_unique_literal_path n (comma_chart_value p (comma_marker_source left)) target"
    and second: "comma_unique_literal_path m (comma_chart_value p (comma_marker_source right)) target"
  shows "left = right \<and> n = m"
proof -
  have equal: "n = m \<and> comma_chart_value p (comma_marker_source left) =
    comma_chart_value p (comma_marker_source right)"
    by (rule comma_marker_same_scale_no_merge[OF left right exponent first second])
  have "left = right" by (rule comma_marker_rendering_injective[OF left right exponent phase]) (use equal in simp)
  with equal show ?thesis by simp
qed


lemma comma_marker_outgoing_target_phase:
  assumes member: "target \<in> set (comma_marker_outgoing phase outcome)"
  shows "(case target of Comma_Marker_Entry x r \<Rightarrow> r = (phase+1) mod 924
    | Comma_Marker_Boundary north a r \<Rightarrow> r = phase)"
  using member by (cases outcome; auto split: comma_finite_position.splits)

lemma comma_marker_incoming_same_phase:
  assumes left: "left \<in> comma_marker_carrier" and right: "right \<in> comma_marker_carrier"
    and first: "target \<in> set (comma_marker_outgoing (comma_marker_phase left) a)"
    and second: "target \<in> set (comma_marker_outgoing (comma_marker_phase right) b)"
  shows "comma_marker_phase left = comma_marker_phase right"
proof -
  have bound: "comma_marker_phase left < 924" "comma_marker_phase right < 924"
    using comma_marker_source_admitted[OF left] comma_marker_source_admitted[OF right] by simp_all
  have a: "(case target of Comma_Marker_Entry x r \<Rightarrow> r = (comma_marker_phase left+1) mod 924
    | Comma_Marker_Boundary north d r \<Rightarrow> r = comma_marker_phase left)"
    by (rule comma_marker_outgoing_target_phase[OF first])
  have b: "(case target of Comma_Marker_Entry x r \<Rightarrow> r = (comma_marker_phase right+1) mod 924
    | Comma_Marker_Boundary north d r \<Rightarrow> r = comma_marker_phase right)"
    by (rule comma_marker_outgoing_target_phase[OF second])
  have shift: "(r+1) mod 924 = (if r=923 then 0 else Suc r)" if "r<924" for r
  proof (cases "r=923")
    case True then show ?thesis by simp
  next
    case False
    have "Suc r<924" using False that by arith
    then show ?thesis using False by simp
  qed
  show ?thesis using a b shift[OF bound(1)] shift[OF bound(2)]
    by (cases target; auto split: if_splits)
qed

ML \<open>
  val checked = @{thms comma_marker_same_scale_physical comma_marker_same_scale_no_merge
    comma_marker_rendering_injective comma_marker_same_scale_paths_injective
    comma_marker_outgoing_target_phase comma_marker_incoming_same_phase};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Marker same-scale no-merge"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
