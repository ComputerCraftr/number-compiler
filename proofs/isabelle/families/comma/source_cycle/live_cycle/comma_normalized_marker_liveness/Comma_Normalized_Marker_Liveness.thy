theory Comma_Normalized_Marker_Liveness
  imports Comma_Normalized_Marker.Comma_Normalized_Marker
    Comma_Symbolic_Future_Physical.Comma_Symbolic_Future_Physical
    Comma_Symbolic_Source_Point_Unique.Comma_Symbolic_Source_Point_Unique
begin

definition comma_marker_live_rep :: "comma_round_marker \<times> nat \<Rightarrow> bool" where
  "comma_marker_live_rep state \<longleftrightarrow>
    (case state of (marker,p) \<Rightarrow> marker \<in> comma_marker_carrier \<and> 5 \<le> p \<and>
      p mod 924 = comma_marker_phase marker \<and>
      comma_literal_unbounded (comma_chart_value p (comma_marker_source marker)))"

definition comma_marker_rep_edge :: "comma_round_marker \<times> nat \<Rightarrow> comma_round_marker \<times> nat \<Rightarrow> bool" where
  "comma_marker_rep_edge left right \<longleftrightarrow> (\<exists>marker p following next_p elapsed terminal outcome.
      left=(marker,p) \<and> right=(following,next_p) \<and>
      comma_symbolic_round_receipt p (comma_marker_source marker) = (elapsed,terminal,outcome) \<and>
      following \<in> set (comma_marker_outgoing (comma_marker_phase marker) outcome) \<and>
      next_p = (case outcome of Comma_Round_Cross child \<Rightarrow> Suc p | _ \<Rightarrow> p))"

theorem comma_marker_live_rep_successor:
  assumes live: "comma_marker_live_rep (marker,p)"
  shows "\<exists>following. comma_marker_rep_edge (marker,p) following \<and> comma_marker_live_rep following"
proof -
  have member: "marker \<in> comma_marker_carrier" and exponent: "5 \<le> p"
    and phase: "p mod 924 = comma_marker_phase marker"
    and unbounded: "comma_literal_unbounded (comma_chart_value p (comma_marker_source marker))"
    using live by (auto simp: comma_marker_live_rep_def)
  note admitted = comma_marker_source_admitted[OF member]
  obtain elapsed terminal outcome where receipt:
    "comma_symbolic_round_receipt p (comma_marker_source marker) = (elapsed,terminal,outcome)"
    by (cases "comma_symbolic_round_receipt p (comma_marker_source marker)") (auto split: prod.splits)
  have unique: "comma_unique_literal_path elapsed (comma_chart_value p (comma_marker_source marker))
      (comma_chart_value p terminal)"
    using comma_symbolic_round_receipt_unique[OF exponent admitted(1)] receipt by simp
  have terminal_live: "comma_literal_unbounded (comma_chart_value p terminal)"
    using comma_unique_literal_path_unbounded[OF unique] unbounded by simp
  have closed: "outcome \<noteq> Comma_Round_Invalid \<and>
      set (comma_marker_outgoing (comma_marker_phase marker) outcome) \<subseteq> comma_marker_carrier"
    by (rule comma_marker_actual_round_closed[OF member exponent phase receipt])
  have chart: "comma_round_admitted terminal \<and>
    (case outcome of Comma_Round_Fork a d \<Rightarrow> comma_finite_step (p mod 924) terminal = Comma_Fork a d
     | Comma_Round_Landmine d \<Rightarrow> comma_finite_step (p mod 924) terminal = Comma_Landmine d | _ \<Rightarrow> True)"
    using comma_symbolic_round_terminal_chart[OF admitted(1), of p] receipt by simp
  have normal: "(case outcome of
      Comma_Round_Cross child \<Rightarrow> (\<exists>x\<le>90. child = Comma_Entry 1 1 x)
    | Comma_Round_Fork a d \<Rightarrow> d=0 \<and> 2\<le>a \<and> a\<le>9
    | Comma_Round_Landmine d \<Rightarrow> d=0 | Comma_Round_Invalid \<Rightarrow> False)"
    using comma_decisive_round_normalized[OF admitted(1,2), of "p mod 924"]
      comma_symbolic_round_receipt_control[of p "comma_marker_source marker"] receipt by simp
  show ?thesis
  proof (cases outcome)
    case (Comma_Round_Cross child)
    obtain x where x: "x \<le> 90" "child = Comma_Entry 1 1 x" using normal Comma_Round_Cross by auto
    have terminal: "terminal = child"
      by (rule comma_point_cross_receipt_terminal[OF admitted(1) exponent]) (use receipt Comma_Round_Cross in simp)
    let ?following = "Comma_Marker_Entry x ((comma_marker_phase marker+1) mod 924)"
    have following: "?following \<in> set (comma_marker_outgoing (comma_marker_phase marker) outcome)"
      using Comma_Round_Cross x by simp
    have phase_add: "(p+1) mod 924 = ((p mod 924)+1) mod 924"
      by (simp only: mod_add_left_eq)
    have next_phase: "Suc p mod 924 = (comma_marker_phase marker+1) mod 924"
      using phase_add phase by simp
    have valid: "comma_marker_live_rep (?following,Suc p)"
      using closed following terminal_live terminal x exponent next_phase
      by (auto simp: comma_marker_live_rep_def comma_chart_value_def)
    show ?thesis using receipt following valid Comma_Round_Cross
      by (auto simp: comma_marker_rep_edge_def)
  next
    case (Comma_Round_Fork a d)
    have d: "d = 0" using normal Comma_Round_Fork by simp
    obtain child_value where child: "comma_child (comma_chart_value p terminal) child_value"
      and alive: "comma_literal_unbounded child_value"
      using comma_literal_unbounded_has_child[OF terminal_live] by blast
    have "child_value = comma_near_boundary a p \<or> child_value = comma_zero_boundary a p"
      using comma_terminal_chart_ordered_children[of terminal p a d child_value] chart exponent child Comma_Round_Fork d by simp
    then have boundary_child: "child_value = comma_near_boundary a p \<or> child_value = comma_zero_boundary a p" .
    have a_positive: "0 < a" using normal Comma_Round_Fork by simp
    have near_value: "comma_near_boundary a p = comma_chart_value p
        (comma_marker_source (Comma_Marker_Boundary True a (comma_marker_phase marker)))"
      using a_positive by (simp add: comma_chart_value_def comma_near_boundary_def)
    have zero_value: "comma_zero_boundary a p = comma_chart_value p
        (comma_marker_source (Comma_Marker_Boundary False a (comma_marker_phase marker)))"
      by (simp add: comma_chart_value_def comma_zero_boundary_def)
    obtain north where child_value:
      "child_value = comma_chart_value p (comma_marker_source (Comma_Marker_Boundary north a (comma_marker_phase marker)))"
      using boundary_child near_value zero_value by blast
    let ?following = "Comma_Marker_Boundary north a (comma_marker_phase marker)"
    have following: "?following \<in> set (comma_marker_outgoing (comma_marker_phase marker) outcome)"
      using Comma_Round_Fork by (cases north) simp_all
    have valid: "comma_marker_live_rep (?following,p)"
      using closed following exponent phase alive child_value by (auto simp: comma_marker_live_rep_def)
    show ?thesis using receipt following valid Comma_Round_Fork by (auto simp: comma_marker_rep_edge_def)
  next
    case (Comma_Round_Landmine d)
    have no_child: "\<nexists>v. comma_child (comma_chart_value p terminal) v"
      using comma_terminal_chart_landmine_no_child[of terminal p d] chart exponent Comma_Round_Landmine by simp
    show ?thesis using comma_literal_unbounded_has_child[OF terminal_live] no_child by blast
  qed (use closed in simp)
qed

lemma comma_marker_live_rep_infinite_path:
  assumes "comma_marker_live_rep start"
  shows "\<exists>path. path 0 = start \<and> (\<forall>i. comma_marker_live_rep (path i) \<and>
    comma_marker_rep_edge (path i) (path (Suc i)))"
proof -
  have successor: "\<And>s. comma_marker_live_rep s \<Longrightarrow>
    \<exists>t. comma_marker_rep_edge s t \<and> comma_marker_live_rep t"
    using comma_marker_live_rep_successor by (case_tac s) auto
  have initial: "\<exists>s. comma_marker_live_rep s \<and> (0 = (0::nat) \<longrightarrow> s = start)"
    using assms by blast
  have step: "\<And>s i. comma_marker_live_rep s \<and> (i = 0 \<longrightarrow> s = start) \<Longrightarrow>
    \<exists>t. (comma_marker_live_rep t \<and> (Suc i = 0 \<longrightarrow> t = start)) \<and>
      comma_marker_rep_edge s t"
  proof -
    fix s and i :: nat
    assume premise: "comma_marker_live_rep s \<and> (i = 0 \<longrightarrow> s = start)"
    have live: "comma_marker_live_rep s" using premise by (rule conjunct1)
    obtain t where edge: "comma_marker_rep_edge s t" and target: "comma_marker_live_rep t"
      using successor[OF live] by blast
    show "\<exists>t. (comma_marker_live_rep t \<and> (Suc i = 0 \<longrightarrow> t = start)) \<and>
        comma_marker_rep_edge s t"
      by (rule exI[of _ t]) (use edge target in simp)
  qed
  obtain path where path: "\<forall>i. (comma_marker_live_rep (path i) \<and>
      (i = 0 \<longrightarrow> path i = start)) \<and> comma_marker_rep_edge (path i) (path (Suc i))"
    using dependent_nat_choice[
      where P="\<lambda>i s. comma_marker_live_rep s \<and> (i = 0 \<longrightarrow> s = start)"
        and Q="\<lambda>_ s t. comma_marker_rep_edge s t", OF initial step] by blast
  show ?thesis using path by blast
qed

ML \<open>
  val checked = @{thms comma_marker_live_rep_successor comma_marker_live_rep_infinite_path};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Marker physical liveness"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
