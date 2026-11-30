theory Comma_Marker_Stream_Unique
  imports Comma_Source20_Marker_Rejection.Comma_Source20_Marker_Rejection
    Comma_Source20_Symbolic_Unique.Comma_Source20_Symbolic_Unique
begin

text \<open>Compare literal streams only through checked source-round cuts
and their actual children. No query depends on a graph rank or index key.\<close>

lemma comma_crossing_round_duration_positive:
  assumes "comma_symbolic_round_receipt p source = (duration,endpoint,Comma_Round_Cross child)"
  shows "0 < duration"
  using assms
  by (subst (asm) comma_symbolic_round_receipt.simps)
    (auto simp: Let_def split: prod.splits comma_finite_move.splits if_splits)

lemma comma_unique_round_stream_cut:
  assumes unique: "comma_unique_literal_path duration initial endpoint"
    and left: "left 0 = initial" "\<And>i. comma_child (left i) (left (Suc i))"
    and right: "right 0 = initial" "\<And>i. comma_child (right i) (right (Suc i))"
    and bound: "index \<le> duration"
  shows "left index = right index"
proof -
  obtain middle where prefix: "comma_unique_literal_path index initial middle"
    using comma_unique_literal_path_prefix[OF unique bound] by blast
  have lp: "comma_literal_path index initial (left index)"
    using comma_infinite_literal_prefix[where path=left and n=index, OF left(2)] left(1) by simp
  have rp: "comma_literal_path index initial (right index)"
    using comma_infinite_literal_prefix[where path=right and n=index, OF right(2)] right(1) by simp
  have "left index=middle" by (rule comma_unique_literal_path_endpoint[OF prefix lp])
  moreover have "right index=middle" by (rule comma_unique_literal_path_endpoint[OF prefix rp])
  ultimately show ?thesis by simp
qed

lemma comma_infinite_stream_suffix_unbounded:
  assumes edges: "\<And>i. comma_child (stream i) (stream (Suc i))"
  shows "comma_literal_unbounded (stream start)"
proof -
  let ?tail = "\<lambda>i. stream (start+i)"
  have initial: "?tail 0 = stream start" by simp
  have tail_edges: "comma_child (?tail i) (?tail (Suc i))" for i
    using edges[of "start+i"] by simp
  show ?thesis by (rule comma_literal_infinite_path_unbounded[OF initial tail_edges])
qed

locale comma_marker_live_choice =
  fixes S :: "comma_round_marker set"
  assumes carrier: "S \<subseteq> comma_marker_carrier"
    and selected: "\<And>q. q \<in> S \<Longrightarrow> \<exists>!r. r \<in> S \<and> comma_marker_edge q r"
    and rejected: "\<And>q r other p. q \<in> S \<Longrightarrow> r \<in> S \<Longrightarrow>
      comma_marker_edge q r \<Longrightarrow> comma_marker_edge q other \<Longrightarrow>
      r \<noteq> other \<Longrightarrow> \<not> comma_marker_live_rep (other,p)"
begin

lemma stream_selected_round:
  assumes source: "marker \<in> S" and exponent: "5 \<le> p"
    and phase: "p mod 924 = comma_marker_phase marker"
    and initial: "stream 0 = comma_chart_value p (comma_marker_source marker)"
    and edges: "\<And>i. comma_child (stream i) (stream (Suc i))"
  obtains duration endpoint following next_p hop where
    "comma_unique_literal_path duration (comma_chart_value p (comma_marker_source marker)) endpoint"
    "following \<in> S" "comma_marker_edge marker following" "5 \<le> next_p" "next_p mod 924 = comma_marker_phase following"
    "0 < hop" "duration \<le> hop" "hop \<le> Suc duration"
    "duration = fst (comma_symbolic_round_receipt p (comma_marker_source marker))"
    "next_p = (case following of Comma_Marker_Entry _ _ \<Rightarrow> Suc p | Comma_Marker_Boundary _ _ _ \<Rightarrow> p)"
    "hop = (case following of Comma_Marker_Entry _ _ \<Rightarrow> duration | Comma_Marker_Boundary _ _ _ \<Rightarrow> Suc duration)"
    "stream hop = comma_chart_value next_p (comma_marker_source following)"
proof -
  have marker: "marker \<in> comma_marker_carrier" using source carrier by blast
  note admitted = comma_marker_source_admitted[OF marker]
  obtain elapsed endpoint outcome where receipt:
    "comma_symbolic_round_receipt p (comma_marker_source marker) = (elapsed,endpoint,outcome)"
    by (cases "comma_symbolic_round_receipt p (comma_marker_source marker)") (auto split: prod.splits)
  have path: "comma_unique_literal_path elapsed (comma_chart_value p (comma_marker_source marker))
      (comma_chart_value p endpoint)"
    using comma_symbolic_round_receipt_unique[OF exponent admitted(1)] receipt by simp
  have prefix: "comma_literal_path elapsed (comma_chart_value p (comma_marker_source marker)) (stream elapsed)"
    using comma_infinite_literal_prefix[where path=stream and n=elapsed, OF edges] initial by simp
  have at_endpoint: "stream elapsed = comma_chart_value p endpoint"
    by (rule comma_unique_literal_path_endpoint[OF path prefix])
  obtain following where following: "following \<in> S" "comma_marker_edge marker following"
    using selected[OF source] by blast
  have closed: "outcome \<noteq> Comma_Round_Invalid \<and>
      set (comma_marker_outgoing (comma_marker_phase marker) outcome) \<subseteq> comma_marker_carrier"
    by (rule comma_marker_actual_round_closed[OF marker exponent phase receipt])
  have control: "comma_decisive_endpoint_round (comma_marker_phase marker) (comma_marker_source marker) = outcome"
    using comma_symbolic_round_receipt_control[of p "comma_marker_source marker"] receipt phase by simp
  have outgoing: "following \<in> set (comma_marker_outgoing (comma_marker_phase marker) outcome)"
    using following(2) control by (simp add: comma_marker_edge_def)
  have next_marker: "following \<in> comma_marker_carrier" using following(1) carrier by blast
  have chart: "comma_round_admitted endpoint \<and>
      (case outcome of Comma_Round_Fork a d \<Rightarrow> comma_finite_step (p mod 924) endpoint = Comma_Fork a d
       | Comma_Round_Landmine d \<Rightarrow> comma_finite_step (p mod 924) endpoint = Comma_Landmine d | _ \<Rightarrow> True)"
    using comma_symbolic_round_terminal_chart[OF admitted(1), of p] receipt by simp
  have normal: "(case outcome of
      Comma_Round_Cross child \<Rightarrow> (\<exists>x\<le>90. child = Comma_Entry 1 1 x)
    | Comma_Round_Fork a d \<Rightarrow> d=0 \<and> 2\<le>a \<and> a\<le>9
    | Comma_Round_Landmine d \<Rightarrow> d=0 | Comma_Round_Invalid \<Rightarrow> False)"
    using comma_decisive_round_normalized[OF admitted(1,2), of "p mod 924"] control phase by simp
  show thesis
  proof (cases outcome)
    case (Comma_Round_Cross child)
    obtain x where child: "x\<le>90" "child=Comma_Entry 1 1 x" using normal Comma_Round_Cross by auto
    have endpoint: "endpoint=child"
      by (rule comma_point_cross_receipt_terminal[OF admitted(1) exponent]) (use receipt Comma_Round_Cross in simp)
    have next_eq: "following=Comma_Marker_Entry x ((comma_marker_phase marker+1) mod 924)"
      using outgoing child Comma_Round_Cross by simp
    have positive: "0<elapsed"
      by (rule comma_crossing_round_duration_positive) (use receipt Comma_Round_Cross in simp)
    have phase_add: "(p+1) mod 924 = ((p mod 924)+1) mod 924"
      by (simp only: mod_add_left_eq)
    have next_phase: "Suc p mod 924 = comma_marker_phase following"
      using phase_add phase next_eq by simp
    have stream_at_cut: "stream elapsed = comma_chart_value (Suc p) (comma_marker_source following)"
      using at_endpoint endpoint child next_eq by (simp add: comma_chart_value_def)
    show thesis by (rule that[OF path following(1,2), where next_p="Suc p" and hop=elapsed])
      (use exponent next_phase positive stream_at_cut receipt next_eq in auto)
  next
    case (Comma_Round_Fork a d)
    have zero: "d=0" using normal Comma_Round_Fork by simp
    have fork_step: "comma_finite_step (p mod 924) endpoint = Comma_Fork a 0"
      using chart Comma_Round_Fork zero by simp
    have next_form: "\<exists>north. following = Comma_Marker_Boundary north a (comma_marker_phase marker)"
      using outgoing Comma_Round_Fork by auto
    obtain north where next_eq: "following = Comma_Marker_Boundary north a (comma_marker_phase marker)"
      using next_form by blast
    have child: "comma_child (comma_chart_value p endpoint) (stream (Suc elapsed))"
      using edges[of elapsed] at_endpoint by simp
    have alternatives: "stream (Suc elapsed) = comma_near_boundary a p \<or>
        stream (Suc elapsed) = comma_zero_boundary a p"
      using comma_terminal_chart_ordered_children[of endpoint p a 0 "stream (Suc elapsed)"]
        chart exponent fork_step child by simp
    have a_positive: "0 < a" using normal Comma_Round_Fork by simp
    have near_value: "comma_near_boundary a p = comma_chart_value p
        (comma_marker_source (Comma_Marker_Boundary True a (comma_marker_phase marker)))"
      using a_positive by (simp add: comma_chart_value_def comma_near_boundary_def)
    have zero_value: "comma_zero_boundary a p = comma_chart_value p
        (comma_marker_source (Comma_Marker_Boundary False a (comma_marker_phase marker)))"
      by (simp add: comma_chart_value_def comma_zero_boundary_def)
    have "\<exists>north. stream (Suc elapsed) = comma_chart_value p
        (comma_marker_source (Comma_Marker_Boundary north a (comma_marker_phase marker)))"
    proof (cases "stream (Suc elapsed) = comma_near_boundary a p")
      case True
      show ?thesis by (rule exI[where x=True]) (use True near_value in simp)
    next
      case False
      show ?thesis by (rule exI[where x=False]) (use False alternatives zero_value in auto)
    qed
    then obtain actual_north where actual_value:
      "stream (Suc elapsed) = comma_chart_value p
        (comma_marker_source (Comma_Marker_Boundary actual_north a (comma_marker_phase marker)))" by blast
    let ?actual = "Comma_Marker_Boundary actual_north a (comma_marker_phase marker)"
    have actual_edge: "comma_marker_edge marker ?actual"
      using control Comma_Round_Fork by (cases actual_north) (simp_all add: comma_marker_edge_def)
    have actual_carrier: "?actual \<in> comma_marker_carrier"
      by (rule comma_marker_edge_closed[OF marker actual_edge])
    have suffix_unbounded: "comma_literal_unbounded (stream (Suc elapsed))"
      by (rule comma_infinite_stream_suffix_unbounded[where stream=stream and start="Suc elapsed"]) (rule edges)
    have actual_unbounded: "comma_literal_unbounded (comma_chart_value p (comma_marker_source ?actual))"
      using suffix_unbounded actual_value by simp
    have actual_live: "comma_marker_live_rep (?actual,p)"
      using actual_carrier exponent phase actual_unbounded by (simp add: comma_marker_live_rep_def)
    have same: "following=?actual"
    proof (rule ccontr)
      assume "following \<noteq> ?actual"
      then have "\<not> comma_marker_live_rep (?actual,p)"
        by (rule rejected[OF source following(1) following(2) actual_edge])
      with actual_live show False by contradiction
    qed
    have next_phase: "p mod 924 = comma_marker_phase following" using phase next_eq by simp
    have stream_at_cut: "stream (Suc elapsed) = comma_chart_value p (comma_marker_source following)"
      using actual_value same by simp
    show thesis by (rule that[OF path following(1,2), where next_p=p and hop="Suc elapsed"])
      (use exponent next_phase stream_at_cut receipt next_eq in auto)
  qed (use closed outgoing in auto)
qed

theorem literal_streams_unique:
  assumes source: "marker \<in> S" and exponent: "5 \<le> p"
    and phase: "p mod 924 = comma_marker_phase marker"
    and left_initial: "left 0 = comma_chart_value p (comma_marker_source marker)"
    and right_initial: "right 0 = comma_chart_value p (comma_marker_source marker)"
    and left_edges: "\<And>i. comma_child (left i) (left (Suc i))"
    and right_edges: "\<And>i. comma_child (right i) (right (Suc i))"
  shows "left index = right index"
  using source exponent phase left_initial right_initial left_edges right_edges
proof (induction index arbitrary: marker p left right rule: less_induct)
  case (less index)
  obtain duration endpoint following next_p hop where
    path: "comma_unique_literal_path duration (comma_chart_value p (comma_marker_source marker)) endpoint"
    and following: "following \<in> S" "comma_marker_edge marker following" "5 \<le> next_p"
      "next_p mod 924 = comma_marker_phase following"
    and hop: "0<hop" "duration \<le> hop" "hop \<le> Suc duration"
    and duration: "duration = fst (comma_symbolic_round_receipt p (comma_marker_source marker))"
    and next_p: "next_p = (case following of Comma_Marker_Entry _ _ \<Rightarrow> Suc p | Comma_Marker_Boundary _ _ _ \<Rightarrow> p)"
    and hop_exact: "hop = (case following of Comma_Marker_Entry _ _ \<Rightarrow> duration | Comma_Marker_Boundary _ _ _ \<Rightarrow> Suc duration)"
    and left_at: "left hop = comma_chart_value next_p (comma_marker_source following)"
    by (rule stream_selected_round[OF less.prems(1,2,3,4,6)]) blast
  show ?case
  proof (cases "index \<le> duration")
    case True
    show ?thesis by (rule comma_unique_round_stream_cut[OF path less.prems(4,6,5,7) True])
  next
    case False
    obtain duration' endpoint' following' next_p' hop' where
      following': "following' \<in> S" "comma_marker_edge marker following'" "5 \<le> next_p'"
        "next_p' mod 924 = comma_marker_phase following'"
      and duration': "duration' = fst (comma_symbolic_round_receipt p (comma_marker_source marker))"
      and next_p': "next_p' = (case following' of Comma_Marker_Entry _ _ \<Rightarrow> Suc p | Comma_Marker_Boundary _ _ _ \<Rightarrow> p)"
      and hop_exact': "hop' = (case following' of Comma_Marker_Entry _ _ \<Rightarrow> duration' | Comma_Marker_Boundary _ _ _ \<Rightarrow> Suc duration')"
      and right_at: "right hop' = comma_chart_value next_p' (comma_marker_source following')"
      by (rule stream_selected_round[OF less.prems(1,2,3,5,7)]) blast
    have same: "following=following'" using selected[OF less.prems(1)] following(1,2) following'(1,2) by blast
    have same_p: "next_p=next_p'" using next_p next_p' same by simp
    have same_duration: "duration=duration'" using duration duration' by simp
    have same_hop: "hop=hop'" using hop_exact hop_exact' same same_duration
      by (cases following') simp_all
    have right_at': "right hop = comma_chart_value next_p (comma_marker_source following)"
      using right_at same same_p same_hop by simp
    have bound: "hop \<le> index" using False hop(3) by arith
    have smaller: "index-hop < index" using hop(1) bound by arith
    let ?left = "\<lambda>i. left (hop+i)"
    let ?right = "\<lambda>i. right (hop+i)"
    have left_tail: "comma_child (?left i) (?left (Suc i))" for i
      using less.prems(6)[of "hop+i"] by simp
    have right_tail: "comma_child (?right i) (?right (Suc i))" for i
      using less.prems(7)[of "hop+i"] by simp
    have equal: "?left (index-hop) = ?right (index-hop)"
      by (rule less.IH[OF smaller following(1,3,4)]) (use left_at right_at' left_tail right_tail in auto)
    show ?thesis using equal bound by simp
  qed
qed

end

theorem comma_source20_actual_infinite_streams_unique:
  assumes left_initial: "left 0 = 20" and right_initial: "right 0 = 20"
    and left_edges: "\<And>i. comma_child (left i) (left (Suc i))"
    and right_edges: "\<And>i. comma_child (right i) (right (Suc i))"
  shows "left index = right index"
proof -
  obtain S where subset: "S \<subseteq> comma_marker_carrier"
    and north: "Comma_Marker_Boundary True 2 10 \<in> S"
    and unique: "\<And>q. q \<in> S \<Longrightarrow> \<exists>!selected. selected \<in> S \<and> comma_marker_edge q selected"
    and rejected: "\<And>q selected alternative p. q \<in> S \<Longrightarrow> selected \<in> S \<Longrightarrow>
      comma_marker_edge q selected \<Longrightarrow> comma_marker_edge q alternative \<Longrightarrow>
      selected \<noteq> alternative \<Longrightarrow> \<not> comma_marker_live_rep (alternative,p)"
    by (rule comma_source20_reachable_competing_markers) blast
  interpret source: comma_marker_live_choice S by (standard; fact subset unique rejected)
  show ?thesis
  proof (cases "index \<le> 412987858")
    case True
    show ?thesis by (rule comma_unique_round_stream_cut[OF comma_source20_symbolic_prelude_unique
      left_initial left_edges right_initial right_edges True])
  next
    case False
    have left_north: "left 412987859 = 19999999999"
      by (rule comma_source20_symbolic_first_choice[OF left_initial left_edges comma_source20_zero2_marker_rejected])
    have right_north: "right 412987859 = 19999999999"
      by (rule comma_source20_symbolic_first_choice[OF right_initial right_edges comma_source20_zero2_marker_rejected])
    have bound: "412987859 \<le> index" using False by simp
    let ?left = "\<lambda>i. left (412987859+i)"
    let ?right = "\<lambda>i. right (412987859+i)"
    have l0: "?left 0 = comma_chart_value 10
        (comma_marker_source (Comma_Marker_Boundary True 2 10))"
      using left_north by (simp add: comma_chart_value_def)
    have r0: "?right 0 = comma_chart_value 10
        (comma_marker_source (Comma_Marker_Boundary True 2 10))"
      using right_north by (simp add: comma_chart_value_def)
    have le: "comma_child (?left i) (?left (Suc i))" for i
      using left_edges[of "412987859+i"] by simp
    have re: "comma_child (?right i) (?right (Suc i))" for i
      using right_edges[of "412987859+i"] by simp
    have same: "?left (index-412987859) = ?right (index-412987859)"
      by (rule source.literal_streams_unique[OF north _ _ l0 r0 le re]) simp_all
    show ?thesis using same bound by simp
  qed
qed

ML \<open>
  val checked = @{thms comma_crossing_round_duration_positive comma_unique_round_stream_cut
    comma_infinite_stream_suffix_unbounded comma_marker_live_choice.stream_selected_round comma_marker_live_choice.literal_streams_unique
    comma_source20_actual_infinite_streams_unique};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Literal stream round comparison"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
