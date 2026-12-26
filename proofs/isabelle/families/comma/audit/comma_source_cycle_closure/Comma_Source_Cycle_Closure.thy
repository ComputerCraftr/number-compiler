theory Comma_Source_Cycle_Closure
  imports Comma_Source_Cycle_Marker_Selection.Comma_Source_Cycle_Marker_Selection
begin

text \<open>Restrict the semantic child relation to the checked source cycle.
The other ordered slot remains a legal child. No claim about termination
outside the cycle is needed here.\<close>

definition comma_cycle_source_member where
  "comma_cycle_source_member q \<longleftrightarrow>
    (\<exists>n d. (q,n,d) \<in> set comma_source_live_cycle_candidate)"

lemma comma_cycle_source_edge:
  assumes member: "comma_cycle_source_member q"
  obtains n d r k e where
    "((q,n,d),(r,k,e)) \<in> set (zip comma_source_live_cycle_candidate
      (tl comma_source_live_cycle_candidate @ [hd comma_source_live_cycle_candidate]))"
    "comma_point_cycle_step (q,n,d) (r,k,e)"
    "comma_cycle_source_member r"
proof -
  let ?rows = comma_source_live_cycle_candidate
  obtain n d where row: "(q,n,d) \<in> set ?rows"
    using member unfolding comma_cycle_source_member_def by blast
  have nonempty: "?rows \<noteq> []" using row by auto
  obtain succ_row where succ_row: "succ_row \<in> set ?rows"
    and edge: "((q,n,d),succ_row) \<in> set (zip ?rows (tl ?rows @ [hd ?rows]))"
    by (rule comma_point_cycle_zip_successor[OF nonempty row])
  obtain r k e where split: "succ_row = (r,k,e)" by (cases succ_row) auto
  have step: "comma_point_cycle_step (q,n,d) succ_row"
    using comma_source_live_cycle_checked edge
    by (auto simp: comma_point_cycle_trace_obligations_def list_all_iff)
  show thesis
    by (rule that[OF edge[unfolded split] step[unfolded split]])
      (use succ_row split in \<open>auto simp: comma_cycle_source_member_def\<close>)
qed

lemma comma_cycle_source_live:
  assumes member: "comma_cycle_source_member q"
  shows "\<exists>p. comma_marker_live_rep (comma_marker_from_boundary q,p)"
proof -
  obtain n d r k e where pair: "((q,n,d),(r,k,e)) \<in> set (zip comma_source_live_cycle_candidate
      (tl comma_source_live_cycle_candidate @ [hd comma_source_live_cycle_candidate]))"
    and step: "comma_point_cycle_step (q,n,d) (r,k,e)"
    and following: "comma_cycle_source_member r"
    by (rule comma_cycle_source_edge[OF member])
  have valid: "comma_boundary_valid q"
    using step by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  let ?p = "924 + snd (snd q)"
  have bound: "5 \<le> ?p" by simp
  have phase: "?p mod 924 = snd (snd q)"
    using valid by (auto simp: comma_boundary_valid_def split: prod.splits)
  obtain i j where row: "(q,i,j) \<in> set comma_source_live_cycle_candidate"
    using member unfolding comma_cycle_source_member_def by blast
  have unbounded: "comma_literal_unbounded (comma_boundary_value q ?p)"
    by (rule comma_point_cycle_trace_unbounded[OF comma_source_live_cycle_checked row bound])
      (use phase in simp)
  have chart_eq: "comma_chart_value ?p (comma_marker_source (comma_marker_from_boundary q))
      = comma_boundary_value q ?p"
    using comma_chart_initial_refines_boundary[OF valid, of ?p]
      comma_marker_from_boundary_source(2)[of q] by simp
  show ?thesis
    by (rule exI[of _ ?p])
      (use comma_marker_from_valid_boundary[OF valid] bound phase chart_eq unbounded in
        \<open>simp add: comma_marker_live_rep_def comma_marker_from_boundary_source(1)\<close>)
qed

theorem comma_cycle_source_unique_successor:
  assumes member: "comma_cycle_source_member q"
  shows "\<exists>!r. r \<in> set (comma_semantic_total_children q) \<and> comma_cycle_source_member r"
proof -
  obtain n d r k e where pair: "((q,n,d),(r,k,e)) \<in> set (zip comma_source_live_cycle_candidate
      (tl comma_source_live_cycle_candidate @ [hd comma_source_live_cycle_candidate]))"
    and step: "comma_point_cycle_step (q,n,d) (r,k,e)"
    and following: "comma_cycle_source_member r"
    by (rule comma_cycle_source_edge[OF member])
  note children = comma_source_cycle_ordered_physical_children[OF pair]
  have child: "r \<in> set (comma_semantic_total_children q)"
    using step by (cases r; auto simp: children comma_point_cycle_step_def Let_def split: prod.splits)
  show ?thesis
  proof (rule ex1I[where a=r])
    show "r \<in> set (comma_semantic_total_children q) \<and> comma_cycle_source_member r"
      by (rule conjI[OF child following])
  next
    fix s
    assume other: "s \<in> set (comma_semantic_total_children q) \<and> comma_cycle_source_member s"
    obtain p where live: "comma_marker_live_rep (comma_marker_from_boundary s,p)"
      using comma_cycle_source_live[OF other[THEN conjunct2]] by blast
    have response: "comma_source_fork_response q n d (fst s = Comma_N)"
      using other live step
      by (auto simp: children comma_source_fork_response_def comma_point_cycle_step_def
        Let_def split: prod.splits)
    have side: "(fst s = Comma_N) = (fst r = Comma_N)"
      using response by (simp add: comma_source_cycle_response_iff[OF pair])
    show "s = r" using other child side by (auto simp: children)
  qed
qed

theorem comma_cycle_source_nontermination:
  assumes member: "comma_cycle_source_member q"
  shows "\<not> comma_all_branches_terminate comma_semantic_total_children q"
proof
  assume terminated: "comma_all_branches_terminate comma_semantic_total_children q"
  from terminated member show False
  proof (induction rule: comma_all_branches_terminate.induct)
    case (terminal q)
    then show False using comma_cycle_source_unique_successor[OF terminal.prems] by auto
  next
    case (branch q)
    obtain r where child: "r \<in> set (comma_semantic_total_children q)"
      and succ_row: "comma_cycle_source_member r"
      using comma_cycle_source_unique_successor[OF branch.prems] by blast
    show False by (rule branch.IH[OF child succ_row])
  qed
qed

ML \<open>
  val checked = @{thms comma_cycle_source_unique_successor comma_cycle_source_nontermination};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source cycle semantic closure" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted source cycle closure";
\<close>
end
