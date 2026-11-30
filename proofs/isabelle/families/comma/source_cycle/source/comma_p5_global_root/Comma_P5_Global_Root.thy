theory Comma_P5_Global_Root
  imports Comma_P5_Competing_Walk_Packet.Comma_P5_Competing_Walk_Packet
    Comma_Symbolic_Source_Point_Unique.Comma_Symbolic_Source_Point_Unique
    Comma_Symbolic_Global_Root.Comma_Symbolic_Global_Root
    Comma_Symbolic_Source_Cycle_Witness.Comma_Symbolic_Source_Cycle_Witness
    Comma_Marker_Stream_Unique.Comma_Marker_Stream_Unique
begin

lemma comma_p5_entry_trace_terminal:
  assumes offset: "x \<le> 90"
    and trace: "comma_source_point_trace 5 (Comma_Entry 1 0 x) n terminal"
  obtains duration endpoint where
    "comma_unique_literal_path duration (100000+x) endpoint"
    "\<And>v. comma_child endpoint v \<longleftrightarrow>
      (case terminal of Comma_Terminal_Fork a \<Rightarrow>
        v = comma_near_boundary a (5+n) \<or> v = comma_zero_boundary a (5+n)
      | Comma_Terminal_Landmine \<Rightarrow> False)"
proof -
  have admitted: "comma_round_admitted (Comma_Entry 1 0 x)" using offset by simp
  have initial: "comma_chart_value 5 (Comma_Entry 1 0 x) = 100000+x"
    by (simp add: comma_chart_value_def)
  obtain duration last chart steps where chart: "comma_round_admitted chart"
    and receipt: "comma_symbolic_round_receipt (5+n) chart =
      (steps,last,comma_source_trace_terminal_result terminal)"
    and path: "comma_unique_literal_path duration (100000+x) (comma_chart_value (5+n) last)"
  proof (rule comma_source_point_trace_unique[where p=5, OF trace _ admitted])
    show "5 \<le> (5::nat)" by simp
    show "5 = (5::nat) mod 924" by simp
    fix duration last chart steps
    assume chart: "comma_round_admitted chart"
      and receipt: "comma_symbolic_round_receipt (5+n) chart =
        (steps,last,comma_source_trace_terminal_result terminal)"
      and path: "comma_unique_literal_path duration (comma_chart_value 5 (Comma_Entry 1 0 x))
        (comma_chart_value (5+n) last)"
    have final_path: "comma_unique_literal_path duration (100000+x) (comma_chart_value (5+n) last)"
      using path by (simp only: initial)
    show thesis by (rule that[OF chart receipt final_path])
  qed
  have exp: "5 \<le> 5+n" by simp
  note facts = comma_symbolic_round_terminal_chart[OF chart, of "5+n"] receipt
  have terminal_chart: "comma_round_admitted last"
    using facts by (cases terminal; simp add: comma_source_trace_terminal_result_def)
  have children: "comma_child (comma_chart_value (5+n) last) v \<longleftrightarrow>
      (case terminal of Comma_Terminal_Fork a \<Rightarrow>
        v = comma_near_boundary a (5+n) \<or> v = comma_zero_boundary a (5+n)
      | Comma_Terminal_Landmine \<Rightarrow> False)" for v
  proof (cases terminal)
    case Comma_Terminal_Landmine
    have law: "comma_finite_step ((5+n) mod 924) last = Comma_Landmine 0"
      using facts Comma_Terminal_Landmine by (simp add: comma_source_trace_terminal_result_def)
    show ?thesis using comma_terminal_chart_landmine_no_child[OF terminal_chart exp law] Comma_Terminal_Landmine by simp
  next
    case (Comma_Terminal_Fork a)
    have law: "comma_finite_step ((5+n) mod 924) last = Comma_Fork a 0"
      using facts Comma_Terminal_Fork by (simp add: comma_source_trace_terminal_result_def)
    show ?thesis using comma_terminal_chart_ordered_children[OF terminal_chart exp law, of v] Comma_Terminal_Fork by simp
  qed
  show thesis
  proof (rule that)
    show "comma_unique_literal_path duration (100000+x) (comma_chart_value (5+n) last)" by (rule path)
    show "comma_child (comma_chart_value (5+n) last) v \<longleftrightarrow>
      (case terminal of Comma_Terminal_Fork a \<Rightarrow>
        v = comma_near_boundary a (5+n) \<or> v = comma_zero_boundary a (5+n)
      | Comma_Terminal_Landmine \<Rightarrow> False)" for v by (rule children)
  qed
qed

lemma comma_p5_landmine_dead:
  assumes "x \<le> 90" "comma_source_point_trace 5 (Comma_Entry 1 0 x) n Comma_Terminal_Landmine"
  shows "\<not> comma_literal_unbounded (100000+x)"
proof
  assume live: "comma_literal_unbounded (100000+x)"
  obtain duration endpoint where path: "comma_unique_literal_path duration (100000+x) endpoint"
    and children: "\<And>v. \<not> comma_child endpoint v"
    using comma_p5_entry_trace_terminal[OF assms] by auto
  have terminal_live: "comma_literal_unbounded endpoint"
    using comma_unique_literal_path_unbounded[OF path] live by simp
  obtain v where edge: "comma_child endpoint v"
    using comma_literal_unbounded_has_child[OF terminal_live] by blast
  show False using children[of v] edge by contradiction
qed

lemma comma_p5_fork_competitors_dead:
  assumes offset: "x \<le> 90"
    and trace: "comma_source_point_trace 5 (Comma_Entry 1 0 x) n (Comma_Terminal_Fork a)"
    and digit: "2 \<le> a" "a \<le> 9"
    and north: "\<not> comma_marker_live_rep (Comma_Marker_Boundary True a ((5+n) mod 924),5+n)"
    and zero: "\<not> comma_marker_live_rep (Comma_Marker_Boundary False a ((5+n) mod 924),5+n)"
  shows "\<not> comma_literal_unbounded (100000+x)"
proof -
  have member: "Comma_Marker_Boundary north a ((5+n) mod 924) \<in> comma_marker_carrier" for north
    by (rule comma_marker_boundary_member[OF digit]) simp
  have north_dead: "\<not> comma_literal_unbounded (comma_near_boundary a (5+n))"
    using north member[of True] digit
    by (simp add: comma_marker_live_rep_def comma_chart_value_def comma_near_boundary_def)
  have zero_dead: "\<not> comma_literal_unbounded (comma_zero_boundary a (5+n))"
    using zero member[of False]
    by (simp add: comma_marker_live_rep_def comma_chart_value_def comma_zero_boundary_def)
  show ?thesis
  proof
    assume live: "comma_literal_unbounded (100000+x)"
    obtain duration endpoint where path: "comma_unique_literal_path duration (100000+x) endpoint"
      and children: "\<And>v. comma_child endpoint v \<longleftrightarrow>
        v = comma_near_boundary a (5+n) \<or> v = comma_zero_boundary a (5+n)"
      using comma_p5_entry_trace_terminal[OF offset trace] by auto
    have "comma_literal_unbounded endpoint" using comma_unique_literal_path_unbounded[OF path] live by simp
    then obtain v where edge: "comma_child endpoint v" and child_live: "comma_literal_unbounded v"
      using comma_literal_unbounded_has_child by blast
    have choice: "v = comma_near_boundary a (5+n) \<or> v = comma_zero_boundary a (5+n)"
      by (rule iffD1[OF children[of v] edge])
    show False using choice child_live north_dead zero_dead by auto
  qed
qed

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt;
  fun scope stage work = Comma_Proof_Profile.semantic_scope
    "Comma_P5_Global_Root" "source-point" NONE NONE stage (fn _ => work ());
  val nat = HOLogic.mk_number @{typ nat} o IntInf.fromInt;
  fun number t = IntInf.toInt (snd (HOLogic.dest_number t));
  fun unpack th =
    let val proposition = HOLogic.dest_Trueprop (Thm.prop_of th)
    in case strip_comb proposition of
        (Const (name,_),[_,_]) => if name = @{const_name HOL.conj} then
          unpack (@{thm conjunct1} OF [th]) @ unpack (@{thm conjunct2} OF [th])
        else [th]
      | _ => if proposition aconv @{term True} then [] else [th]
    end;
  val packet = scope "unpack-packet" (fn () => unpack @{thm comma_p5_genuine_competing_packet});
  fun is_entry th =
    let val (head,_) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of th))
    in head aconv @{term comma_source_point_trace} end;
  val entries = filter is_entry packet;
  val rejected = filter_out is_entry packet;
  fun rejection target =
    let
      fun marker th =
        let
          val (_,args) = strip_comb (HOLogic.dest_not (HOLogic.dest_Trueprop (Thm.prop_of th)))
          val pair = (case args of [arg] => arg | _ => error "invalid rejected marker theorem")
        in fst (HOLogic.dest_prod pair) end;
    in case filter (fn th => marker th aconv target) rejected of
      [th] => th | _ => error "P5 physical root proof missing exact marker rejection" end;
  fun prove prop = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop prop) (fn _ => simp_tac arithmetic 1);
  fun less a b = prove (HOLogic.mk_binrel @{const_name less_eq} (nat a,nat b));
  fun marker north digit phase = @{term Comma_Marker_Boundary} $
    (if north then @{term True} else @{term False}) $ nat digit $ nat phase;
  fun issue entry =
    let
      val (_,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of entry));
      val (position,count,terminal) = (case args of [_,a,b,c] => (a,b,c) | _ => error "bad entry trace");
      val (_,positions) = strip_comb position;
      val x = (case positions of [_,_,v] => number v | _ => error "bad entry position");
      val (head,terms) = strip_comb terminal;
      val fact = if head aconv @{term Comma_Terminal_Landmine} andalso null terms then
          @{thm comma_p5_landmine_dead} OF [less x 90,entry]
        else if head aconv @{term Comma_Terminal_Fork} then
          let
            val digit = (case terms of [d] => number d | _ => error "bad P5 fork");
            val phase = (5 + number count) mod 924;
            val rule = Simplifier.full_simplify arithmetic
              (@{thm comma_p5_fork_competitors_dead} OF [less x 90,entry,less 2 digit,less digit 9]);
          in rule OF [rejection (marker true digit phase), rejection (marker false digit phase)] end
        else error "bad P5 terminal";
    in (x,fact) end;
  fun offset entry =
    let val (_,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of entry));
        val position = nth args 1;
        val (_,parts) = strip_comb position;
    in number (nth parts 2) end;
  val selected = filter (fn entry => offset entry <> 3) entries;
  val issued = scope "issue-exclusions" (fn () => map issue selected);
  val _ = if length entries=46 andalso length issued=45 andalso
      forall (fn (_,th) => null (Thm.hyps_of th) andalso Thm.nprems_of th=0 andalso
        null (Thm.tpairs_of th)) issued then ()
    else error "incomplete or open P5 entry exclusion";
  val _ = scope "dependency-audit" (fn () =>
    if null (Thm_Deps.all_oracles (map snd issued)) andalso
      not (Thm_Deps.has_skip_proof (map snd issued)) then ()
    else error "P5 entry exclusion proof dependency audit failed");
  val (_,next) = Local_Theory.note ((Binding.name "comma_p5_closed_entry_exclusions",[]),map snd issued) lthy;
in next end
\<close>

lemma comma_p5_closed_genuine_entry:
  assumes "x \<le> 90" "x < 10*((x+9) mod 10)+1" "comma_literal_unbounded (100000+x)"
  shows "x=3"
proof -
  have "x \<in> set comma_p5_genuine_offsets"
    using assms(1,2) by (simp add: comma_p5_genuine_offsets_member)
  then show ?thesis using assms(3) comma_p5_closed_entry_exclusions
    by (auto simp: comma_p5_genuine_offsets_def)
qed

theorem comma_source20_global_decimal_root:
  fixes root :: nat
  assumes "root \<in> comma_decimal_roots"
  shows "comma_literal_unbounded root \<longleftrightarrow> root=20"
proof -
  have entries: "x=3 \<or> x=34 \<or> x=75"
    if "x \<le> 90" "x < 10*((x+9) mod 10)+1" "comma_literal_unbounded (100000+x)" for x
    using comma_p5_closed_genuine_entry[OF that] by simp
  show ?thesis by (rule comma_symbolic_global_root_from_first_entries
    [OF assms entries comma_source20_north_source_live])
qed

theorem comma_source20_actual_unbounded:
  "comma_literal_unbounded 20"
  by (rule comma_literal_unbounded_prefix[OF comma_source20_symbolic_north_literal_path
    comma_source20_north_source_live])

theorem comma_source20_actual_stream_exists_unique:
  "\<exists>!path :: nat \<Rightarrow> nat. path 0=20 \<and> (\<forall>i. comma_child (path i) (path (Suc i)))"
proof -
  obtain path where initial: "path 0=20" and edges: "\<And>i. comma_child (path i) (path (Suc i))"
    using comma_literal_unbounded_infinite_path[OF comma_source20_actual_unbounded] by blast
  have unique: "other=path" if "other 0=20" "\<forall>i. comma_child (other i) (other (Suc i))" for other
  proof (rule ext)
    fix i
    show "other i=path i"
    proof (rule comma_source20_actual_infinite_streams_unique[where left=other and right=path])
      show "other 0=20" by (rule that(1))
      show "path 0=20" by (rule initial)
      show "comma_child (other j) (other (Suc j))" for j using that(2) by blast
      show "comma_child (path j) (path (Suc j))" for j by (rule edges)
    qed
  qed
  show ?thesis using initial edges unique by blast
qed

lemma comma_root_reach_literal_path:
  assumes "rtranclp comma_child source target"
  shows "\<exists>n. comma_literal_path n source target"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (intro exI[of _ 0]) (simp add: comma_literal_path.zero)
next
  case (step middle target)
  then show ?case by (metis comma_literal_path_snoc)
qed

lemma comma_root_literal_path_order:
  assumes "comma_literal_path n source target"
  shows "source \<le> target"
  using assms
proof (induction rule: comma_literal_path.induct)
  case zero
  then show ?case by simp
next
  case (step source middle n target)
  have "source < middle" by (rule comma_child_strict_growth[OF step.hyps(1)])
  then show ?case using step.IH by arith
qed

theorem comma_source20_least_positive_unbounded:
  assumes "0 < source" "comma_literal_unbounded source"
  shows "20 \<le> source"
proof -
  obtain root where root: "root \<in> comma_decimal_roots" and reach: "rtranclp comma_child root source"
    using comma_every_positive_has_decimal_root[OF assms(1)] by blast
  obtain n where path: "comma_literal_path n root source"
    using comma_root_reach_literal_path[OF reach] by blast
  have "comma_literal_unbounded root" by (rule comma_literal_unbounded_prefix[OF path assms(2)])
  then have "root=20" using comma_source20_global_decimal_root[OF root] by simp
  then show ?thesis using comma_root_literal_path_order[OF path] by simp
qed

ML \<open>
  val checked = @{thms comma_p5_entry_trace_terminal comma_p5_landmine_dead comma_p5_fork_competitors_dead
    comma_p5_closed_entry_exclusions comma_p5_closed_genuine_entry comma_source20_global_decimal_root
    comma_source20_actual_unbounded comma_source20_actual_stream_exists_unique
    comma_root_reach_literal_path comma_root_literal_path_order comma_source20_least_positive_unbounded};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Concrete P5 global root" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Concrete P5 global root"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
