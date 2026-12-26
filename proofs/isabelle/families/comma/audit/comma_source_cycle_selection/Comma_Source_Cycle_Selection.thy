theory Comma_Source_Cycle_Selection
  imports Comma_Physical_Cycle_Selection.Comma_Physical_Cycle_Selection
    Comma_Symbolic_Source_Live_Cycle_Assembly.Comma_Symbolic_Source_Live_Cycle_Assembly
begin

text \<open>The existing checked assembly supplies the cycle obligations. Its
ordered actions, wrap and occurrence weights remain separately owned.\<close>

theorem comma_source_live_cycle_selects_unique_physical_child:
  fixes q following :: comma_boundary_state
  assumes checked: "comma_semantic_summary_checked height terminal"
    and member: "(q,crossings,digit) \<in> set comma_source_live_cycle_candidate"
    and pair: "((q,crossings,digit),(following,next_crossings,next_digit)) \<in>
      set (zip comma_source_live_cycle_candidate
        (tl comma_source_live_cycle_candidate @ [hd comma_source_live_cycle_candidate]))"
  shows "following \<in> set (comma_semantic_total_children q) \<and>
    \<not> comma_all_branches_terminate comma_semantic_total_children following \<and>
    (\<forall>other \<in> set (comma_semantic_total_children q).
      \<not> comma_all_branches_terminate comma_semantic_total_children other \<longrightarrow> other = following)"
  by (rule comma_checked_cycle_selects_unique_physical_child
      [OF checked comma_source_live_cycle_checked member pair])

ML \<open>
  val checked = @{thms comma_source_live_cycle_selects_unique_physical_child};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Checked source cycle physical selection" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted source cycle physical selection";
\<close>
end
