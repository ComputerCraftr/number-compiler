theory Comma_Physical_Cycle_Selection
  imports Comma_Physical_Fork_Choice.Comma_Physical_Fork_Choice
    Comma_Symbolic_Source_Cycle_Physical.Comma_Symbolic_Source_Cycle_Physical
begin

text \<open>Checked cycle obligations fix source points and their ordered physical
successors. The semantic summary supplies totality; neither a historical
class identifier nor an occurrence weight is used as a selection authority.\<close>

lemma comma_source_point_trace_functional:
  assumes first: "comma_source_point_trace phase position crossings terminal"
    and second: "comma_source_point_trace phase position crossings' terminal'"
  shows "crossings = crossings' \<and> terminal = terminal'"
  using first second
proof (induction arbitrary: crossings' terminal' rule: comma_source_point_trace.induct)
  case fork
  note view = comma_source_point_trace_first_step[OF fork.prems]
  show ?case using view fork.hyps by auto
next
  case landmine
  note view = comma_source_point_trace_first_step[OF landmine.prems]
  show ?case using view landmine.hyps by auto
next
  case (cross phase x position prior_crossings terminal)
  note view = comma_source_point_trace_first_step[OF cross.prems]
  obtain y remaining where count: "crossings' = Suc remaining"
    and transition: "comma_decisive_endpoint_round phase position =
      Comma_Round_Cross (Comma_Entry 1 1 y)"
    and tail: "comma_source_point_trace ((phase+1) mod 924) (Comma_Entry 1 0 y)
      remaining terminal'"
    using view cross.hyps(3) by auto
  have same: "y = x" using transition cross.hyps(3) by simp
  have shortened: "comma_source_point_trace ((phase+1) mod 924) (Comma_Entry 1 0 x)
      remaining terminal'"
    using tail same by simp
  have equal: "prior_crossings = remaining \<and> terminal = terminal'"
    by (rule cross.IH[OF shortened])
  show ?case using count equal by simp
qed

lemma comma_point_decade_control:
  assumes entry: "position = Comma_Entry 1 0 x" and small: "x \<le> 90"
  shows "comma_decade_control (Comma_Decade phase x) =
    comma_decade_decode phase (comma_decisive_endpoint_round phase position)"
proof -
  have admitted: "comma_round_admitted position" using entry small by (auto; arith)
  show ?thesis
    by (simp only: comma_decisive_endpoint_round_refines_close[OF admitted]
        comma_decade_control.simps entry[symmetric]; simp split: prod.splits)
qed

lemma comma_point_trace_decade_summary:
  fixes initial :: nat
  assumes trace: "comma_source_point_trace phase position crossings terminal"
    and entry: "position = Comma_Entry 1 0 initial" and bound: "initial \<le> 90"
  shows "comma_decade_exact_summary (Comma_Decade phase initial) crossings terminal"
  using trace entry bound
proof (induction arbitrary: initial rule: comma_source_point_trace.induct)
  case (fork phase position a)
  show ?case by (rule comma_decade_exact_summary.fork)
    (simp only: comma_point_decade_control[OF fork.prems] fork.hyps(2) comma_decade_decode.simps)
next
  case (landmine phase position)
  show ?case by (rule comma_decade_exact_summary.landmine)
    (simp only: comma_point_decade_control[OF landmine.prems] landmine.hyps(2) comma_decade_decode.simps)
next
  case (cross phase x position prior_crossings terminal)
  have control: "comma_decade_control (Comma_Decade phase initial) =
      Comma_Decade_Continue (Comma_Decade ((phase+1) mod 924) x)"
    by (subst comma_point_decade_control[OF cross.prems], simp add: cross.hyps(3) cross.hyps(2))
  show ?case by (rule comma_decade_exact_summary.crossing[OF control])
    (rule cross.IH[OF refl cross.hyps(2)])
qed

text \<open>An actual finite source trace supplies semantic domain for either
terminal.  No global summary reader or historical class is needed.\<close>

lemma comma_source_trace_boundary_semantics:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings terminal"
  shows "comma_boundary_summary_semantics q (comma_summary_outcome crossings terminal)"
proof -
  obtain kind a r where q: "q = (kind,a,r)" by (cases q) auto
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using valid by (cases kind; auto simp: q comma_finite_initial_def comma_boundary_valid_def)
  obtain n t event where close:
    "comma_round_close r (comma_finite_initial q) = (n,t,event)"
    by (cases "comma_round_close r (comma_finite_initial q)") auto
  have event: "comma_decisive_endpoint_round r (comma_finite_initial q) = event"
    using comma_decisive_endpoint_round_refines_close[OF admitted, of r] close by simp
  note view = comma_source_point_trace_first_step[OF trace]
  consider (fork) digit where "crossings = 0" "terminal = Comma_Terminal_Fork digit"
      "event = Comma_Round_Fork digit 0"
    | (landmine) "crossings = 0" "terminal = Comma_Terminal_Landmine"
      "event = Comma_Round_Landmine 0"
    | (cross) x prior where "x \<le> 90" "crossings = Suc prior"
      "event = Comma_Round_Cross (Comma_Entry 1 1 x)"
      "comma_source_point_trace ((r+1) mod 924) (Comma_Entry 1 0 x) prior terminal"
    using view event by (auto simp: q)
  then show ?thesis
  proof cases
    case (fork digit)
    then show ?thesis using valid close by (auto simp: q comma_boundary_summary_semantics_def)
  next
    case landmine
    then show ?thesis using valid close by (auto simp: q comma_boundary_summary_semantics_def)
  next
    case (cross x prior)
    have summary: "comma_decade_exact_summary (Comma_Decade ((r+1) mod 924) x)
        prior terminal"
      by (rule comma_point_trace_decade_summary[OF cross(4)]) (use cross in simp_all)
    have domain: "comma_decade_admitted (Comma_Decade ((r+1) mod 924) x)"
      using cross(1) by simp
    show ?thesis using valid close cross domain
      apply (simp add: q comma_boundary_summary_semantics_def Let_def)
      apply (rule exI[where x=prior])
      apply (rule exI[where x=terminal])
      using summary by simp
  qed
qed

lemma comma_source_trace_total_boundary:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings terminal"
  shows "comma_semantic_macro_defined q"
    "comma_semantic_total_macro q = comma_summary_outcome crossings terminal"
proof -
  have semantics: "comma_boundary_summary_semantics q (comma_summary_outcome crossings terminal)"
    by (rule comma_source_trace_boundary_semantics[OF valid trace])
  show "comma_semantic_macro_defined q"
    using semantics by (auto simp: comma_semantic_macro_defined_def)
  show "comma_semantic_total_macro q = comma_summary_outcome crossings terminal"
    by (rule comma_semantic_total_macro_agrees[OF semantics])
qed

lemma comma_cycle_step_semantic_fork:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
  shows "comma_semantic_total_macro q = Comma_Fork_At digit crossings"
  using comma_source_trace_total_boundary(2)[OF valid trace] by simp

lemma comma_cycle_unbounded_nonterminating:
  fixes q :: comma_boundary_state
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
    and exponent: "5 \<le> p" and phase: "p mod 924 = snd (snd q)"
    and live: "comma_literal_unbounded (comma_boundary_value q p)"
  shows "\<not> comma_all_branches_terminate comma_semantic_total_children q"
proof
  assume finite: "comma_all_branches_terminate comma_semantic_total_children q"
  have defined: "comma_semantic_macro_defined state" if "comma_boundary_valid state" for state
    using comma_semantic_total_boundary_checked[OF checked that]
    unfolding comma_semantic_macro_defined_def by blast
  have no_path: "\<not> (\<exists>path :: nat \<Rightarrow> nat. path 0 = comma_boundary_value q p \<and>
      (\<forall>j. comma_child (path j) (path (Suc j))))"
    by (rule comma_semantic_terminating_no_infinite_literal_path[OF _ finite valid exponent phase])
      (rule defined)
  show False using no_path comma_literal_unbounded_infinite_path[OF live] by contradiction
qed

theorem comma_checked_cycle_selects_unique_physical_child:
  fixes q following :: comma_boundary_state
  assumes checked: "comma_semantic_summary_checked height terminal"
    and cycle: "comma_point_cycle_trace_obligations rows"
    and member: "(q,crossings,digit) \<in> set rows"
    and pair: "((q,crossings,digit),(following,next_crossings,next_digit)) \<in>
      set (zip rows (tl rows @ [hd rows]))"
  shows "following \<in> set (comma_semantic_total_children q) \<and>
    \<not> comma_all_branches_terminate comma_semantic_total_children following \<and>
    (\<forall>other \<in> set (comma_semantic_total_children q).
      \<not> comma_all_branches_terminate comma_semantic_total_children other \<longrightarrow> other = following)"
proof -
  let ?rows = rows
  let ?p = "924 + snd (snd q)"
  have nonempty: "?rows \<noteq> []" using cycle by (simp add: comma_point_cycle_trace_obligations_def)
  have all: "list_all (\<lambda>(row,following). comma_point_cycle_step row following)
      (zip ?rows (tl ?rows @ [hd ?rows]))"
    using cycle
    by (simp add: comma_point_cycle_trace_obligations_def)
  have step: "comma_point_cycle_step (q,crossings,digit) (following,next_crossings,next_digit)"
    using all pair by (auto simp: list_all_iff)
  have right: "(following,next_crossings,next_digit) \<in> set (tl ?rows @ [hd ?rows])"
    by (rule set_zip_rightD[OF pair])
  have tail_subset: "set (tl ?rows) \<subseteq> set ?rows"
    by (cases ?rows) auto
  have head_member: "hd ?rows \<in> set ?rows"
    by (rule hd_in_set[OF nonempty])
  have next_member: "(following,next_crossings,next_digit) \<in> set ?rows"
    using right tail_subset head_member by auto
  have valid: "comma_boundary_valid q" and next_valid: "comma_boundary_valid following"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
    using step by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have phase_bound: "snd (snd q) < 924"
    using valid by (cases q; auto simp: comma_boundary_valid_def split: prod.splits)
  have exponent: "5 \<le> ?p" and phase: "?p mod 924 = snd (snd q)"
    using phase_bound by simp_all
  have target_phase: "snd (snd following) = (snd (snd q) + crossings) mod 924"
    using step by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have shifted_phase: "(?p + crossings) mod 924 = (snd (snd q) + crossings) mod 924"
    by (simp add: add.assoc)
  have next_phase: "(?p + crossings) mod 924 = snd (snd following)"
    using shifted_phase target_phase by simp
  have unbounded: "comma_literal_unbounded (comma_boundary_value q ?p)"
    by (rule comma_point_cycle_trace_unbounded[OF cycle member exponent])
      (use phase in simp)
  have next_unbounded: "comma_literal_unbounded (comma_boundary_value following (?p + crossings))"
    by (rule comma_point_cycle_trace_unbounded[OF cycle next_member])
      (use exponent next_phase in auto)
  have live: "\<not> comma_all_branches_terminate comma_semantic_total_children q"
    by (rule comma_cycle_unbounded_nonterminating[OF checked valid exponent phase unbounded])
  have next_live: "\<not> comma_all_branches_terminate comma_semantic_total_children following"
    by (rule comma_cycle_unbounded_nonterminating[OF checked next_valid _ next_phase next_unbounded])
      (use exponent in simp)
  have fork: "comma_semantic_total_macro q = Comma_Fork_At digit crossings"
    by (rule comma_cycle_step_semantic_fork[OF valid trace])
  have child: "following \<in> set (comma_semantic_total_children q)"
    using step fork
    by (cases following; auto simp: comma_point_cycle_step_def comma_semantic_total_children_def Let_def split: prod.splits comma_boundary_kind.splits)
  have unique: "\<exists>!child. child \<in> set (comma_semantic_total_children q) \<and>
      \<not> comma_all_branches_terminate comma_semantic_total_children child"
    by (rule comma_physical_fork_nonterminating_choice[OF checked valid fork live])
  show ?thesis using child next_live unique by blast
qed

ML \<open>
  val checked = @{thms comma_source_point_trace_functional comma_point_trace_decade_summary
    comma_source_trace_boundary_semantics comma_source_trace_total_boundary
    comma_cycle_unbounded_nonterminating comma_cycle_step_semantic_fork
    comma_checked_cycle_selects_unique_physical_child};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Checked cycle physical selection" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted checked cycle physical selection";
\<close>
end
