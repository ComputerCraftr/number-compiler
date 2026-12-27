theory Comma_P5_Competing_Transport
  imports Comma_Source20_Marker_Rejection.Comma_Source20_Marker_Rejection
    Comma_Ordered_Cycle_Path.Comma_Ordered_Cycle_Path
begin

text \<open>The checked cycle supplies every selected successor's walk back
to its first source without emitting a separate occurrence path. The given
competing target walk remains an independently checked premise.\<close>

lemma comma_checked_cycle_marker_suffix:
  assumes checked: "comma_point_cycle_trace_obligations rows"
    and index: "i + k \<le> length rows" and positive: "0 < length rows"
  shows "\<exists>n. comma_marker_walk n (comma_marker_from_boundary (fst (rows ! (i mod length rows))))
    (comma_marker_from_boundary (fst (rows ! ((i+k) mod length rows))))"
  using index
proof (induction k arbitrary: i)
  case 0
  show ?case by (auto intro: comma_marker_walk.zero)
next
  case (Suc k)
  have i: "i < length rows" using Suc.prems by simp
  obtain a b c where row: "rows ! i = (a,b,c)" by (cases "rows ! i") auto
  obtain d e f where following: "rows ! (Suc i mod length rows) = (d,e,f)"
    by (cases "rows ! (Suc i mod length rows)") auto
  have step: "comma_point_cycle_step (a,b,c) (d,e,f)"
    using checked_cycle_nth_edge[OF checked i] row following by simp
  have head: "comma_marker_walk (Suc b) (comma_marker_from_boundary a)
      (comma_marker_from_boundary d)"
    by (rule comma_point_cycle_step_marker_walk[OF step])
  obtain n where tail: "comma_marker_walk n
      (comma_marker_from_boundary (fst (rows ! (Suc i mod length rows))))
      (comma_marker_from_boundary (fst (rows ! ((Suc i+k) mod length rows))))"
    using Suc.IH[of "Suc i"] Suc.prems by auto
  have tail': "comma_marker_walk n (comma_marker_from_boundary d)
      (comma_marker_from_boundary (fst (rows ! ((Suc i+k) mod length rows))))"
    using tail following by simp
  have joined: "comma_marker_walk (Suc b+n)
      (comma_marker_from_boundary (fst (rows ! (i mod length rows))))
      (comma_marker_from_boundary (fst (rows ! ((Suc i+k) mod length rows))))"
    using comma_marker_walk_append[OF head tail'] row i by simp
  show ?case using joined by (auto simp: add_Suc_right)
qed

lemma comma_checked_cycle_successor_returns:
  assumes checked: "comma_point_cycle_trace_obligations rows" and index: "i < length rows"
  shows "\<exists>n. comma_marker_walk n
    (comma_marker_from_boundary (fst (rows ! (Suc i mod length rows))))
    (comma_marker_from_boundary (fst (hd rows)))"
proof -
  have positive: "0 < length rows" by (rule le_less_trans[OF zero_le index])
  have nonempty: "rows \<noteq> []" using positive by auto
  let ?j = "Suc i mod length rows"
  have j: "?j < length rows" using positive by simp
  have bound: "?j+(length rows-?j) \<le> length rows" using j by simp
  obtain n where walk: "comma_marker_walk n
      (comma_marker_from_boundary (fst (rows ! (?j mod length rows))))
      (comma_marker_from_boundary (fst (rows ! ((?j+(length rows-?j)) mod length rows))))"
    using comma_checked_cycle_marker_suffix[OF checked bound positive] by blast
  show ?thesis using walk j positive nonempty by (auto simp: hd_conv_nth)
qed

lemma comma_p5_cycle_step_trace:
  assumes "comma_point_cycle_step (q,crossings,digit) (next,n,d)"
  shows "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
    crossings (Comma_Terminal_Fork digit)"
  using assms by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)

lemma comma_p5_competing_trace_walk:
  assumes trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
    crossings (Comma_Terminal_Fork digit)"
  shows "comma_marker_walk (Suc crossings) (comma_marker_from_boundary q)
    (Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924))"
  by (rule comma_source_point_trace_marker_walk[OF trace refl
    comma_marker_from_boundary_source(1) comma_marker_from_boundary_source(2)])

lemma comma_p5_competing_cycle_exit:
  assumes trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
    and selected_carrier: "Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924)
      \<in> comma_marker_carrier"
    and selected_walk: "comma_marker_walk n
      (Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924))
      (Comma_Marker_Boundary True 2 10)"
    and source_carrier: "comma_marker_from_boundary q \<in> comma_marker_carrier"
    and target_walk: "comma_marker_walk m
      (Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924)) target"
  shows "\<not> comma_marker_live_rep (target,p)"
proof -
  obtain S where finite: "finite S" and subset: "S \<subseteq> comma_marker_carrier"
    and north: "Comma_Marker_Boundary True 2 10 \<in> S"
    and previous: "\<And>x. x \<in> S \<Longrightarrow> \<exists>y\<in>S. comma_marker_edge y x"
    and successor: "\<And>x. x \<in> S \<Longrightarrow> \<exists>y\<in>S. comma_marker_edge x y"
    by (rule comma_source20_actual_marker_cycle) blast
  have rewind: "source \<in> S" if "comma_marker_walk count source target"
      "source \<in> comma_marker_carrier" "target \<in> S" for count source target
  proof (rule comma_marker_walk_rewind_into_closed[where n=count and target=target])
    show "comma_marker_walk count source target" by (rule that(1))
    show "source \<in> comma_marker_carrier" by (rule that(2))
    show "target \<in> S" by (rule that(3))
    show "S \<subseteq> comma_marker_carrier" by (rule subset)
    show "\<exists>x\<in>S. comma_marker_edge x y" if "y \<in> S" for y
      by (rule previous[OF that])
    show "a=b" if "a \<in> comma_marker_carrier" "b \<in> comma_marker_carrier"
      "comma_marker_edge a z" "comma_marker_edge b z" for a b z
      by (rule comma_marker_incoming_unique[OF that])
  qed
  have selected: "Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924) \<in> S"
    by (rule rewind[OF selected_walk selected_carrier north])
  obtain parent where path: "comma_marker_walk crossings (comma_marker_from_boundary q) parent"
    and edges: "comma_marker_edge parent (Comma_Marker_Boundary True digit ((snd (snd q)+crossings) mod 924))"
      "comma_marker_edge parent (Comma_Marker_Boundary False digit ((snd (snd q)+crossings) mod 924))"
    by (rule comma_source_trace_shared_fork_parent[OF trace comma_marker_from_boundary_source(1)
      comma_marker_from_boundary_source(2)]) blast
  have parent_carrier: "parent \<in> comma_marker_carrier"
    by (rule comma_marker_walk_closed[OF path source_carrier])
  have selected_edge: "comma_marker_edge parent
      (Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924))"
    using edges by (cases north; simp_all)
  have exit_edge: "comma_marker_edge parent
      (Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924))"
    using edges by (cases north; simp_all)
  have selected_step: "comma_marker_walk (Suc 0) parent
      (Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924))"
    by (rule comma_marker_walk.step[OF selected_edge comma_marker_walk.zero])
  have selected_path: "comma_marker_walk 1 parent
      (Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924))"
    using selected_step by simp
  have parent: "parent \<in> S"
    by (rule rewind[OF selected_path parent_carrier selected])
  have incoming: "a=b" if "a \<in> S" "b \<in> S" "x \<in> S"
      "comma_marker_edge a x" "comma_marker_edge b x" for a b x
  proof -
    have a: "a \<in> comma_marker_carrier" by (rule subsetD[OF subset that(1)])
    have b: "b \<in> comma_marker_carrier" by (rule subsetD[OF subset that(2)])
    show ?thesis by (rule comma_marker_incoming_unique[OF a b that(4,5)])
  qed
  have internal_unique: "left=right" if "q' \<in> S" "left \<in> S" "right \<in> S"
      "comma_marker_edge q' left" "comma_marker_edge q' right" for q' left right
  proof (rule comma_finite_marker_unique_internal_successor[where S=S and a=q'])
    show "finite S" by (rule finite)
    show "\<exists>u\<in>S. comma_marker_edge u x" if "x \<in> S" for x by (rule previous[OF that])
    show "\<exists>u\<in>S. comma_marker_edge x u" if "x \<in> S" for x by (rule successor[OF that])
    show "a=b" if "a \<in> S" "b \<in> S" "z \<in> S"
        "comma_marker_edge a z" "comma_marker_edge b z" for a b z
      by (rule incoming[OF that])
    show "q' \<in> S" "left \<in> S" "right \<in> S" "comma_marker_edge q' left" "comma_marker_edge q' right"
      by (rule that)+
  qed
  have outside: "Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924) \<notin> S"
  proof
    assume alternative: "Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924) \<in> S"
    have "Comma_Marker_Boundary north digit ((snd (snd q)+crossings) mod 924) =
      Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924)"
      by (rule internal_unique[OF parent selected alternative selected_edge exit_edge])
    then show False by simp
  qed
  show ?thesis
  proof (rule comma_marker_exit_reachable_rejected[where live_cycle=S and source=parent
      and rejected="Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924)" and n=m])
    show "parent \<in> comma_marker_carrier" by (rule parent_carrier)
    show "parent \<in> S" by (rule parent)
    show "\<exists>y\<in>S. comma_marker_admitted_edge y x" if "x \<in> S" for x
      using previous[OF that] subset by blast
    show "comma_marker_edge parent (Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924))"
      by (rule exit_edge)
    show "Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924) \<notin> S"
      by (rule outside)
    show "comma_marker_walk m (Comma_Marker_Boundary (\<not> north) digit ((snd (snd q)+crossings) mod 924)) target"
      by (rule target_walk)
  qed
qed

text \<open>At an indexed checked source edge, the successor walk required by
P5 follows from the generic cycle theorem. The other branch's actual walk
is still supplied and checked separately.\<close>

theorem comma_p5_checked_cycle_descendant_rejected:
  fixes q following :: comma_boundary_state
  assumes index: "i < length comma_source_live_cycle_candidate"
    and row: "comma_source_live_cycle_candidate ! i = (q,crossings,digit)"
    and following: "comma_source_live_cycle_candidate !
      (Suc i mod length comma_source_live_cycle_candidate) = (following,next_crossings,next_digit)"
    and target_walk: "comma_marker_walk m
      (Comma_Marker_Boundary (\<not> (fst following = Comma_N)) digit
        ((snd (snd q)+crossings) mod 924)) target"
  shows "\<not> comma_marker_live_rep (target,p)"
proof -
  let ?rows = comma_source_live_cycle_candidate
  let ?j = "Suc i mod length ?rows"
  have step: "comma_point_cycle_step (q,crossings,digit) (following,next_crossings,next_digit)"
    using checked_cycle_nth_edge[OF comma_source_live_cycle_checked index] row following by simp
  have trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
    by (rule comma_p5_cycle_step_trace[OF step])
  have valid: "comma_boundary_valid q" "comma_boundary_valid following"
    using step by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have source_carrier: "comma_marker_from_boundary q \<in> comma_marker_carrier"
    by (rule comma_marker_from_valid_boundary[OF valid(1)])
  have next_carrier: "comma_marker_from_boundary following \<in> comma_marker_carrier"
    by (rule comma_marker_from_valid_boundary[OF valid(2)])
  have selected: "comma_marker_from_boundary following =
      Comma_Marker_Boundary (fst following = Comma_N) digit
        ((snd (snd q)+crossings) mod 924)"
    using step by (cases following; auto simp: comma_point_cycle_step_def Let_def
      split: prod.splits comma_boundary_kind.splits)
  have selected_carrier: "Comma_Marker_Boundary (fst following = Comma_N) digit
      ((snd (snd q)+crossings) mod 924) \<in> comma_marker_carrier"
    using next_carrier selected by simp
  have root: "comma_marker_from_boundary (fst (hd ?rows)) = Comma_Marker_Boundary True 2 10"
    by (simp add: comma_source_live_cycle_candidate_shape(2))
  obtain n where selected_walk: "comma_marker_walk n
      (Comma_Marker_Boundary (fst following = Comma_N) digit
        ((snd (snd q)+crossings) mod 924)) (Comma_Marker_Boundary True 2 10)"
    using comma_checked_cycle_successor_returns[OF comma_source_live_cycle_checked index]
      following selected root by auto
  show ?thesis by (rule comma_p5_competing_cycle_exit
    [OF trace selected_carrier selected_walk source_carrier target_walk])
qed

ML \<open>
  val checked = @{thms comma_checked_cycle_marker_suffix comma_checked_cycle_successor_returns
    comma_p5_cycle_step_trace comma_p5_competing_trace_walk comma_p5_competing_cycle_exit
    comma_p5_checked_cycle_descendant_rejected};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 competing marker transport" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing marker transport"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
