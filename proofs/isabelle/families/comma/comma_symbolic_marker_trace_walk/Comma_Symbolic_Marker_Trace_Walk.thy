theory Comma_Symbolic_Marker_Trace_Walk
  imports Comma_Normalized_Marker.Comma_Normalized_Marker
    Comma_Symbolic_Source_Live_Cycle_Candidate.Comma_Symbolic_Source_Live_Cycle_Candidate
begin

text \<open>Edges are the actual typed one-round source outcomes. The walk
length counts genuine Cross rounds followed by the selected Fork child; it
is not a semantic key, rank, fuel, or assumed termination argument.\<close>

definition comma_marker_edge :: "comma_round_marker \<Rightarrow> comma_round_marker \<Rightarrow> bool" where
  "comma_marker_edge source target \<longleftrightarrow>
    target \<in> set (comma_marker_outgoing (comma_marker_phase source)
      (comma_decisive_endpoint_round (comma_marker_phase source) (comma_marker_source source)))"

inductive comma_marker_walk :: "nat \<Rightarrow> comma_round_marker \<Rightarrow> comma_round_marker \<Rightarrow> bool" where
  zero: "comma_marker_walk 0 source source"
| step: "\<lbrakk>comma_marker_edge source middle; comma_marker_walk n middle target\<rbrakk>
    \<Longrightarrow> comma_marker_walk (Suc n) source target"

lemma comma_marker_walk_append:
  assumes "comma_marker_walk n source middle" "comma_marker_walk m middle target"
  shows "comma_marker_walk (n+m) source target"
  using assms by (induction arbitrary: m target rule: comma_marker_walk.induct)
    (auto intro: comma_marker_walk.intros)

lemma comma_marker_edge_closed:
  assumes source: "source \<in> comma_marker_carrier" and edge: "comma_marker_edge source target"
  shows "target \<in> comma_marker_carrier"
proof -
  let ?phase = "comma_marker_phase source"
  let ?p = "?phase + 924"
  have phase: "?p mod 924 = ?phase"
    using comma_marker_source_admitted(3)[OF source] by simp
  obtain elapsed endpoint outcome where receipt:
    "comma_symbolic_round_receipt ?p (comma_marker_source source) = (elapsed,endpoint,outcome)"
    by (cases "comma_symbolic_round_receipt ?p (comma_marker_source source)") auto
  have control: "comma_decisive_endpoint_round ?phase (comma_marker_source source) = outcome"
    using comma_symbolic_round_receipt_control[of ?p "comma_marker_source source"] receipt phase by simp
  have closed: "set (comma_marker_outgoing ?phase outcome) \<subseteq> comma_marker_carrier"
    using comma_marker_actual_round_closed[OF source _ phase receipt] by simp
  show ?thesis using edge closed control by (auto simp: comma_marker_edge_def)
qed

lemma comma_marker_walk_closed:
  assumes "comma_marker_walk n source target" "source \<in> comma_marker_carrier"
  shows "target \<in> comma_marker_carrier"
  using assms by (induction rule: comma_marker_walk.induct)
    (auto intro: comma_marker_edge_closed)

theorem comma_source_point_trace_marker_walk:
  assumes trace: "comma_source_point_trace phase position crossings terminal"
    and fork: "terminal = Comma_Terminal_Fork digit"
    and source_phase: "comma_marker_phase marker = phase"
    and source_position: "comma_marker_source marker = position"
  shows "comma_marker_walk (Suc crossings) marker
    (Comma_Marker_Boundary north digit ((phase+crossings) mod 924))"
  using trace fork source_phase source_position
proof (induction arbitrary: marker digit rule: comma_source_point_trace.induct)
  case (fork phase position a)
  have edge: "comma_marker_edge marker (Comma_Marker_Boundary north a phase)"
    using fork.hyps(2) fork.prems(2,3) by (cases north) (simp_all add: comma_marker_edge_def)
  have "comma_marker_walk (Suc 0) marker (Comma_Marker_Boundary north a phase)"
    by (rule comma_marker_walk.step[OF edge comma_marker_walk.zero])
  then have walk: "comma_marker_walk 1 marker (Comma_Marker_Boundary north a phase)" by simp
  show ?case using walk fork.hyps(1) fork.prems(1) by simp
next
  case (landmine phase position)
  then show ?case by simp
next
  case (cross phase x position count terminal)
  let ?next = "Comma_Marker_Entry x ((phase+1) mod 924)"
  have edge: "comma_marker_edge marker ?next"
    using cross.hyps(3) cross.prems(2,3) by (simp add: comma_marker_edge_def)
  have tail: "comma_marker_walk (Suc count) ?next
      (Comma_Marker_Boundary north digit ((((phase+1) mod 924)+count) mod 924))"
    by (rule cross.IH[OF cross.prems(1)]) simp_all
  have whole: "comma_marker_walk (Suc (Suc count)) marker
      (Comma_Marker_Boundary north digit ((((phase+1) mod 924)+count) mod 924))"
    by (rule comma_marker_walk.step[OF edge tail])
  show ?case using whole by (simp add: mod_add_left_eq add.assoc add_Suc_right)
qed

fun comma_marker_from_boundary :: "comma_boundary_state \<Rightarrow> comma_round_marker" where
  "comma_marker_from_boundary (kind,a,phase) = Comma_Marker_Boundary (kind=Comma_N) a phase"

lemma comma_marker_from_boundary_source:
  "comma_marker_phase (comma_marker_from_boundary q) = snd (snd q)"
  "comma_marker_source (comma_marker_from_boundary q) = comma_finite_initial q"
  by (cases q; auto simp: comma_finite_initial_def split: prod.splits comma_boundary_kind.splits)+

lemma comma_point_cycle_step_marker_walk:
  assumes "comma_point_cycle_step (q,crossings,digit) (following,next_crossings,next_digit)"
  shows "comma_marker_walk (Suc crossings) (comma_marker_from_boundary q)
    (comma_marker_from_boundary following)"
proof -
  obtain kind a phase where q: "q=(kind,a,phase)" by (cases q; auto)
  obtain kind' a' phase' where following: "following=(kind',a',phase')" by (cases following; auto)
  have trace: "comma_source_point_trace phase (comma_finite_initial q) crossings (Comma_Terminal_Fork digit)"
    and digit: "a'=digit" and phase: "phase'=(phase+crossings) mod 924"
    using assms by (auto simp: comma_point_cycle_step_def Let_def q following)
  have marker_phase: "comma_marker_phase (comma_marker_from_boundary q) = phase"
    using comma_marker_from_boundary_source(1)[of q] by (simp add: q)
  note walk = comma_source_point_trace_marker_walk[OF trace refl marker_phase
    comma_marker_from_boundary_source(2)[of q], where north="kind'=Comma_N"]
  show ?thesis using walk digit phase by (simp add: following)
qed

lemma comma_marker_walk_zero_eq:
  "comma_marker_walk 0 source target \<Longrightarrow> target=source"
  by (erule comma_marker_walk.cases) auto

lemma comma_marker_walk_last:
  assumes walk: "comma_marker_walk n source target" and positive: "0<n"
  obtains before count where "comma_marker_walk count source before" "comma_marker_edge before target"
  using walk positive
proof (induction arbitrary: thesis rule: comma_marker_walk.induct)
  case (zero source)
  then show ?case by simp
next
  case (step source middle n target)
  show ?case
  proof (cases n)
    case 0
    have zero: "comma_marker_walk 0 middle target" using step.hyps(2) 0 by simp
    have target: "target=middle" by (rule comma_marker_walk_zero_eq[OF zero])
    have empty: "comma_marker_walk 0 source source" by (rule comma_marker_walk.zero)
    have edge: "comma_marker_edge source target" using step.hyps(1) target by simp
    show ?thesis by (rule step.prems(1)[OF empty edge])
  next
    case (Suc k)
    obtain before count where path: "comma_marker_walk count middle before"
      and edge: "comma_marker_edge before target"
      using step.IH Suc by blast
    have head: "comma_marker_walk (Suc count) source before"
      by (rule comma_marker_walk.step[OF step.hyps(1) path])
    show ?thesis by (rule step.prems(1)[OF head edge])
  qed
qed

lemma comma_marker_walk_first:
  assumes "comma_marker_walk n source target" "0<n"
  obtains after count where "comma_marker_edge source after" "comma_marker_walk count after target"
  using assms by (cases rule: comma_marker_walk.cases) auto

theorem comma_marker_closed_walk_internal_predecessors:
  assumes cycle: "comma_marker_walk (Suc n) start start"
    and admitted: "start \<in> comma_marker_carrier"
  obtains S where "finite S" "S \<subseteq> comma_marker_carrier" "start \<in> S"
    "\<And>y. y \<in> S \<Longrightarrow> \<exists>x\<in>S. comma_marker_edge x y"
    "\<And>x. x \<in> S \<Longrightarrow> \<exists>y\<in>S. comma_marker_edge x y"
proof -
  let ?S = "{x \<in> comma_marker_carrier. (\<exists>i. comma_marker_walk i start x) \<and>
    (\<exists>j. comma_marker_walk j x start)}"
  have finite: "finite ?S" by (rule finite_subset[OF _ comma_marker_carrier_finite]) auto
  have subset: "?S \<subseteq> comma_marker_carrier" by auto
  have start: "start \<in> ?S" using admitted comma_marker_walk.zero by blast
  have predecessor: "\<exists>x\<in>?S. comma_marker_edge x y" if member: "y \<in> ?S" for y
  proof -
    obtain to_y from_y where to_y: "comma_marker_walk to_y start y"
      and from_y: "comma_marker_walk from_y y start" using member by blast
    have positive_path: "\<exists>k. 0<k \<and> comma_marker_walk k start y"
    proof (cases "y=start")
      case True
      then show ?thesis using cycle by auto
    next
      case False
      have "to_y \<noteq> 0"
      proof
        assume zero: "to_y = 0"
        have "comma_marker_walk 0 start y" using to_y zero by simp
        then have "y = start" by (rule comma_marker_walk_zero_eq)
        with False show False by contradiction
      qed
      then show ?thesis using to_y by auto
    qed
    then obtain k where k: "0<k" "comma_marker_walk k start y" by blast
    obtain x count where prefix: "comma_marker_walk count start x" and edge: "comma_marker_edge x y"
      by (rule comma_marker_walk_last[OF k(2,1)]) blast
    have x_admitted: "x \<in> comma_marker_carrier"
      by (rule comma_marker_walk_closed[OF prefix admitted])
    have back_walk: "comma_marker_walk (Suc from_y) x start"
      by (rule comma_marker_walk.step[OF edge from_y])
    have "x \<in> ?S" using x_admitted prefix back_walk by blast
    then show ?thesis using edge by blast
  qed
  have successor: "\<exists>y\<in>?S. comma_marker_edge x y" if member: "x \<in> ?S" for x
  proof -
    obtain to_x from_x where to_x: "comma_marker_walk to_x start x"
      and from_x: "comma_marker_walk from_x x start" using member by blast
    have positive_path: "\<exists>k. 0<k \<and> comma_marker_walk k x start"
    proof (cases "x=start")
      case True
      then show ?thesis using cycle by auto
    next
      case False
      have "from_x \<noteq> 0"
      proof
        assume zero: "from_x = 0"
        have "comma_marker_walk 0 x start" using from_x zero by simp
        then have "start = x" by (rule comma_marker_walk_zero_eq)
        with False show False by simp
      qed
      then show ?thesis using from_x by auto
    qed
    then obtain k where k: "0<k" "comma_marker_walk k x start" by blast
    obtain y count where edge: "comma_marker_edge x y" and tail: "comma_marker_walk count y start"
      by (rule comma_marker_walk_first[OF k(2,1)]) blast
    have y_admitted: "y \<in> comma_marker_carrier"
      by (rule comma_marker_edge_closed[OF _ edge]) (use member in auto)
    have "comma_marker_walk (Suc 0) x y"
      by (rule comma_marker_walk.step[OF edge comma_marker_walk.zero])
    then have one: "comma_marker_walk 1 x y" by simp
    have forward: "comma_marker_walk (to_x+1) start y"
      by (rule comma_marker_walk_append[OF to_x one])
    have "y \<in> ?S" using y_admitted forward tail by blast
    then show ?thesis using edge by blast
  qed
  show thesis by (rule that[OF finite subset start predecessor successor])
qed

lemma comma_point_cycle_step_walk_positive:
  assumes "comma_point_cycle_step row following"
  obtains n where "0<n" "comma_marker_walk n (comma_marker_from_boundary (fst row))
    (comma_marker_from_boundary (fst following))"
proof -
  obtain q crossings digit where row: "row = (q,crossings,digit)"
    by (cases row) (auto split: prod.splits)
  obtain r c a where following: "following = (r,c,a)"
    by (cases following) (auto split: prod.splits)
  have step: "comma_point_cycle_step (q,crossings,digit) (r,c,a)"
    using assms unfolding row following .
  have walk: "comma_marker_walk (Suc crossings) (comma_marker_from_boundary (fst row))
      (comma_marker_from_boundary (fst following))"
    using comma_point_cycle_step_marker_walk[OF step] by (simp only: row following fst_conv)
  show thesis by (rule that[OF _ walk]) simp
qed

lemma comma_marker_cycle_open_walk:
  assumes nonempty: "rows \<noteq> []"
    and steps: "list_all (\<lambda>(row,following). comma_point_cycle_step row following)
      (zip rows (tl rows @ [first]))"
  shows "\<exists>n>0. comma_marker_walk n (comma_marker_from_boundary (fst (hd rows)))
    (comma_marker_from_boundary (fst first))"
  using nonempty steps
proof (induction rows)
  case Nil
  then show ?case by simp
next
  case (Cons row rest)
  note induction_hyp = Cons.IH
  note all_steps = Cons.prems(2)
  show ?case
  proof (cases rest)
    case Nil
    have step: "comma_point_cycle_step row first" using all_steps Nil by simp
    obtain n where n: "0<n" "comma_marker_walk n (comma_marker_from_boundary (fst row))
      (comma_marker_from_boundary (fst first))"
      by (rule comma_point_cycle_step_walk_positive[OF step]) blast
    show ?thesis using n by (auto intro!: exI[of _ n])
  next
    case (Cons following more)
    have step: "comma_point_cycle_step row following" using all_steps Cons by simp
    have remaining: "list_all (\<lambda>(row,following). comma_point_cycle_step row following)
        (zip rest (tl rest @ [first]))" using all_steps Cons by simp
    obtain first_count where first_count: "0<first_count"
      "comma_marker_walk first_count (comma_marker_from_boundary (fst row))
        (comma_marker_from_boundary (fst following))"
      by (rule comma_point_cycle_step_walk_positive[OF step]) blast
    obtain rest_count where rest_count: "0<rest_count"
      "comma_marker_walk rest_count (comma_marker_from_boundary (fst (hd rest)))
        (comma_marker_from_boundary (fst first))"
      using induction_hyp[OF _ remaining] Cons by auto
    have tail_walk: "comma_marker_walk rest_count (comma_marker_from_boundary (fst following))
        (comma_marker_from_boundary (fst first))"
      using rest_count(2) by (simp only: Cons list.sel)
    have joined: "comma_marker_walk (first_count+rest_count) (comma_marker_from_boundary (fst row))
        (comma_marker_from_boundary (fst first))"
      by (rule comma_marker_walk_append[OF first_count(2) tail_walk])
    show ?thesis using first_count joined by auto
  qed
qed

theorem comma_checked_point_cycle_marker_walk:
  assumes checked: "comma_point_cycle_trace_obligations rows"
  obtains n where "0<n" "comma_marker_walk n (comma_marker_from_boundary (fst (hd rows)))
    (comma_marker_from_boundary (fst (hd rows)))"
proof -
  have nonempty: "rows \<noteq> []" and steps:
    "list_all (\<lambda>(row,following). comma_point_cycle_step row following)
      (zip rows (tl rows @ [hd rows]))"
    using checked by (simp_all add: comma_point_cycle_trace_obligations_def)
  show thesis using comma_marker_cycle_open_walk[OF nonempty steps] that by blast
qed

lemma comma_marker_from_valid_boundary:
  "comma_boundary_valid q \<Longrightarrow> comma_marker_from_boundary q \<in> comma_marker_carrier"
  by (cases q; auto simp: comma_boundary_valid_def split: prod.splits
    intro: comma_marker_boundary_member)

lemma comma_marker_head_pair:
  assumes "left \<noteq> []" "right \<noteq> []"
    and "list_all (\<lambda>(row,following). comma_point_cycle_step row following) (zip left right)"
  shows "comma_point_cycle_step (hd left) (hd right)"
  using assms by (cases left; cases right) simp_all

theorem comma_checked_point_cycle_internal_both:
  assumes checked: "comma_point_cycle_trace_obligations rows"
  obtains S where "finite S" "S \<subseteq> comma_marker_carrier"
    "comma_marker_from_boundary (fst (hd rows)) \<in> S"
    "\<And>y. y \<in> S \<Longrightarrow> \<exists>x\<in>S. comma_marker_edge x y"
    "\<And>x. x \<in> S \<Longrightarrow> \<exists>y\<in>S. comma_marker_edge x y"
proof -
  have nonempty: "rows \<noteq> []" and steps:
    "list_all (\<lambda>(row,following). comma_point_cycle_step row following)
      (zip rows (tl rows @ [hd rows]))"
    using checked by (simp_all add: comma_point_cycle_trace_obligations_def)
  obtain n where n: "0<n" and walk: "comma_marker_walk n
    (comma_marker_from_boundary (fst (hd rows))) (comma_marker_from_boundary (fst (hd rows)))"
    by (rule comma_checked_point_cycle_marker_walk[OF checked]) blast
  obtain k where k: "n=Suc k" using n by (cases n) auto
  have first_step: "comma_point_cycle_step (hd rows) (hd (tl rows @ [hd rows]))"
    by (rule comma_marker_head_pair[OF nonempty _ steps]) simp
  have valid: "comma_boundary_valid (fst (hd rows))"
    using first_step by (cases "hd rows"; auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have admitted: "comma_marker_from_boundary (fst (hd rows)) \<in> comma_marker_carrier"
    by (rule comma_marker_from_valid_boundary[OF valid])
  show thesis using comma_marker_closed_walk_internal_predecessors[of k
    "comma_marker_from_boundary (fst (hd rows))"] walk k admitted that by blast
qed

theorem comma_finite_marker_unique_internal_successor:
  assumes finite: "finite S"
    and previous: "\<And>y. y \<in> S \<Longrightarrow> \<exists>x\<in>S. comma_marker_edge x y"
    and successor: "\<And>x. x \<in> S \<Longrightarrow> \<exists>y\<in>S. comma_marker_edge x y"
    and incoming: "\<And>a b target. a \<in> S \<Longrightarrow> b \<in> S \<Longrightarrow> target \<in> S \<Longrightarrow>
      comma_marker_edge a target \<Longrightarrow> comma_marker_edge b target \<Longrightarrow> a=b"
    and a: "a \<in> S" "b \<in> S" "c \<in> S"
    and edges: "comma_marker_edge a b" "comma_marker_edge a c"
  shows "b=c"
proof -
  let ?parent = "\<lambda>y. SOME x. x \<in> S \<and> comma_marker_edge x y"
  have parent: "?parent y \<in> S \<and> comma_marker_edge (?parent y) y" if "y \<in> S" for y
  proof -
    have "\<exists>x. x \<in> S \<and> comma_marker_edge x y" using previous[OF that] by blast
    then show ?thesis by (rule someI_ex)
  qed
  have parent_exact: "?parent y = x" if "x \<in> S" "y \<in> S" "comma_marker_edge x y" for x y
    using incoming[OF _ that(1,2) _ that(3)] parent[OF that(2)] by blast
  have surjective: "S \<subseteq> ?parent ` S"
  proof
    fix x assume x: "x \<in> S"
    obtain y where y: "y \<in> S" "comma_marker_edge x y" using successor[OF x] by blast
    have "?parent y = x" by (rule parent_exact[OF x y])
    then show "x \<in> ?parent ` S" using y by blast
  qed
  have injective: "inj_on ?parent S" by (rule finite_surj_inj[OF finite surjective])
  have "?parent b = a" by (rule parent_exact[OF a(1,2) edges(1)])
  moreover have "?parent c = a" by (rule parent_exact[OF a(1,3) edges(2)])
  ultimately show ?thesis using injective a(2,3) by (auto dest: inj_onD)
qed

corollary comma_marker_different_fork_successor_outside:
  assumes finite: "finite S"
    and previous: "\<And>y. y \<in> S \<Longrightarrow> \<exists>x\<in>S. comma_marker_edge x y"
    and successor: "\<And>x. x \<in> S \<Longrightarrow> \<exists>y\<in>S. comma_marker_edge x y"
    and incoming: "\<And>a b target. a \<in> S \<Longrightarrow> b \<in> S \<Longrightarrow> target \<in> S \<Longrightarrow>
      comma_marker_edge a target \<Longrightarrow> comma_marker_edge b target \<Longrightarrow> a=b"
    and members: "source \<in> S" "selected \<in> S"
    and edges: "comma_marker_edge source selected" "comma_marker_edge source other"
    and different: "selected \<noteq> other"
  shows "other \<notin> S"
proof
  assume other: "other \<in> S"
  have "selected=other"
    by (rule comma_finite_marker_unique_internal_successor[OF finite previous successor incoming
      members other edges])
  with different show False by simp
qed

theorem comma_source_trace_shared_fork_parent:
  assumes trace: "comma_source_point_trace phase position crossings (Comma_Terminal_Fork digit)"
    and source_phase: "comma_marker_phase marker=phase"
    and source_position: "comma_marker_source marker=position"
  obtains parent where
    "comma_marker_walk crossings marker parent"
    "comma_marker_phase parent = (phase+crossings) mod 924"
    "comma_marker_edge parent (Comma_Marker_Boundary True digit ((phase+crossings) mod 924))"
    "comma_marker_edge parent (Comma_Marker_Boundary False digit ((phase+crossings) mod 924))"
proof -
  have result: "\<exists>parent. comma_marker_walk crossings marker parent \<and>
      comma_marker_phase parent = (phase+crossings) mod 924 \<and>
      comma_marker_edge parent (Comma_Marker_Boundary True digit ((phase+crossings) mod 924)) \<and>
      comma_marker_edge parent (Comma_Marker_Boundary False digit ((phase+crossings) mod 924))"
    if "comma_source_point_trace phase position crossings terminal"
      "terminal = Comma_Terminal_Fork digit"
      "comma_marker_phase marker = phase" "comma_marker_source marker = position"
    for phase position crossings terminal digit marker
    using that
  proof (induction arbitrary: marker digit rule: comma_source_point_trace.induct)
    case (fork phase position a)
    have edge: "comma_marker_edge marker (Comma_Marker_Boundary north a phase)" for north
      using fork.hyps(2) fork.prems(2,3) by (cases north) (simp_all add: comma_marker_edge_def)
    show ?case using fork.hyps(1) fork.prems edge[of True] edge[of False]
      by (intro exI[where x=marker]) (simp add: comma_marker_walk.zero)
  next
    case (landmine phase position)
    then show ?case by simp
  next
    case (cross phase x position count terminal)
    let ?next = "Comma_Marker_Entry x ((phase+1) mod 924)"
    have edge: "comma_marker_edge marker ?next"
      using cross.hyps(3) cross.prems by (simp add: comma_marker_edge_def)
    have induction_hyp:
      "\<exists>parent. comma_marker_walk count ?next parent \<and>
       comma_marker_phase parent = (((phase+1) mod 924)+count) mod 924 \<and>
       comma_marker_edge parent (Comma_Marker_Boundary True digit ((((phase+1) mod 924)+count) mod 924)) \<and>
       comma_marker_edge parent (Comma_Marker_Boundary False digit ((((phase+1) mod 924)+count) mod 924))"
      by (rule cross.IH[OF cross.prems(1)]) simp_all
    obtain parent where walk: "comma_marker_walk count ?next parent"
      and parent_phase: "comma_marker_phase parent = (((phase+1) mod 924)+count) mod 924"
      and left: "comma_marker_edge parent (Comma_Marker_Boundary True digit ((((phase+1) mod 924)+count) mod 924))"
      and right: "comma_marker_edge parent (Comma_Marker_Boundary False digit ((((phase+1) mod 924)+count) mod 924))"
      using induction_hyp by blast
    have path: "comma_marker_walk (Suc count) marker parent" by (rule comma_marker_walk.step[OF edge walk])
    show ?case using path parent_phase left right by (auto simp: mod_add_left_eq add.assoc add_Suc_right)
  qed
  show thesis using result[OF trace refl source_phase source_position] by (auto intro: that)
qed

lemma comma_marker_walk_rewind_into_closed:
  assumes walk: "comma_marker_walk n source target" and source: "source \<in> comma_marker_carrier"
    and target: "target \<in> S" and subset: "S \<subseteq> comma_marker_carrier"
    and previous: "\<And>y. y \<in> S \<Longrightarrow> \<exists>x\<in>S. comma_marker_edge x y"
    and incoming: "\<And>a b z. a \<in> comma_marker_carrier \<Longrightarrow> b \<in> comma_marker_carrier \<Longrightarrow>
      comma_marker_edge a z \<Longrightarrow> comma_marker_edge b z \<Longrightarrow> a=b"
  shows "source \<in> S"
  using walk source target
proof (induction rule: comma_marker_walk.induct)
  case (zero source)
  then show ?case by simp
next
  case (step source middle n target)
  have middle_carrier: "middle \<in> comma_marker_carrier"
    by (rule comma_marker_edge_closed[OF step.prems(1) step.hyps(1)])
  have middle: "middle \<in> S" by (rule step.IH[OF middle_carrier step.prems(2)])
  obtain before where before: "before \<in> S" "comma_marker_edge before middle"
    using previous[OF middle] by blast
  have "before \<in> comma_marker_carrier" using before subset by blast
  then have "source=before" by (rule incoming[OF step.prems(1) _ step.hyps(1) before(2)])
  with before show ?case by simp
qed

ML \<open>
  val checked = @{thms comma_marker_walk_append comma_marker_edge_closed comma_marker_walk_closed
    comma_source_point_trace_marker_walk comma_marker_from_boundary_source comma_point_cycle_step_marker_walk
    comma_marker_walk_zero_eq comma_marker_walk_last comma_marker_walk_first comma_marker_closed_walk_internal_predecessors
    comma_point_cycle_step_walk_positive comma_marker_cycle_open_walk comma_checked_point_cycle_marker_walk
    comma_marker_from_valid_boundary comma_marker_head_pair
    comma_checked_point_cycle_internal_both comma_finite_marker_unique_internal_successor
    comma_marker_different_fork_successor_outside comma_source_trace_shared_fork_parent
    comma_marker_walk_rewind_into_closed};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact source marker walk"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
