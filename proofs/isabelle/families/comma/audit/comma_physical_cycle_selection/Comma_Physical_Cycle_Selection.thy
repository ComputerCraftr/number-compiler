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

lemma comma_cycle_step_semantic_fork:
  fixes q :: comma_boundary_state
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
    and live: "\<not> comma_all_branches_terminate comma_semantic_total_children q"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
  shows "comma_semantic_total_macro q = Comma_Fork_At digit crossings"
proof (cases "comma_semantic_total_macro q")
  case (Comma_Landmine_At n)
  have "comma_semantic_total_children q = []"
    by (simp add: comma_semantic_total_children_def Comma_Landmine_At)
  then have "comma_all_branches_terminate comma_semantic_total_children q"
    by (rule comma_all_branches_terminate.terminal)
  with live show ?thesis by contradiction
next
  case (Comma_Fork_At a n)
  have actual: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      n (Comma_Terminal_Fork a)"
    by (rule comma_boundary_fork_source_point_trace[OF checked valid Comma_Fork_At])
  have equal: "crossings = n \<and> Comma_Terminal_Fork digit = Comma_Terminal_Fork a"
    by (rule comma_source_point_trace_functional[OF trace actual])
  show ?thesis using Comma_Fork_At equal by simp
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
    by (rule comma_cycle_step_semantic_fork[OF checked valid live trace])
  have child: "following \<in> set (comma_semantic_total_children q)"
    using step fork
    by (cases following; auto simp: comma_point_cycle_step_def comma_semantic_total_children_def Let_def split: prod.splits comma_boundary_kind.splits)
  have unique: "\<exists>!child. child \<in> set (comma_semantic_total_children q) \<and>
      \<not> comma_all_branches_terminate comma_semantic_total_children child"
    by (rule comma_physical_fork_nonterminating_choice[OF checked valid fork live])
  show ?thesis using child next_live unique by blast
qed

ML \<open>
  val checked = @{thms comma_source_point_trace_functional
    comma_cycle_unbounded_nonterminating comma_cycle_step_semantic_fork
    comma_checked_cycle_selects_unique_physical_child};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Checked cycle physical selection" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted checked cycle physical selection";
\<close>
end
