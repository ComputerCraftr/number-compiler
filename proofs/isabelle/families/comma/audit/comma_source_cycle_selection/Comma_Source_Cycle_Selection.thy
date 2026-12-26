theory Comma_Source_Cycle_Selection
  imports Comma_Physical_Cycle_Selection.Comma_Physical_Cycle_Selection
    Comma_Symbolic_Source_Live_Cycle_Assembly.Comma_Symbolic_Source_Live_Cycle_Assembly
begin

text \<open>The existing checked assembly supplies the cycle obligations. Its
ordered actions, wrap and occurrence weights remain separately owned.\<close>

theorem comma_source_cycle_ordered_physical_children:
  fixes q following :: comma_boundary_state
  assumes pair: "((q,crossings,digit),(following,next_crossings,next_digit)) \<in>
      set (zip comma_source_live_cycle_candidate
        (tl comma_source_live_cycle_candidate @ [hd comma_source_live_cycle_candidate]))"
  shows "comma_semantic_total_children q =
    [(Comma_N,digit,(snd (snd q)+crossings) mod 924),
     (Comma_Z,digit,(snd (snd q)+crossings) mod 924)]"
proof -
  have step: "comma_point_cycle_step (q,crossings,digit) (following,next_crossings,next_digit)"
    using comma_source_live_cycle_checked pair
    by (auto simp: comma_point_cycle_trace_obligations_def list_all_iff)
  have valid: "comma_boundary_valid q"
    and trace: "comma_source_point_trace (snd (snd q)) (comma_finite_initial q)
      crossings (Comma_Terminal_Fork digit)"
    using step by (auto simp: comma_point_cycle_step_def Let_def split: prod.splits)
  have fork: "comma_semantic_total_macro q = Comma_Fork_At digit crossings"
    by (rule comma_cycle_step_semantic_fork[OF valid trace])
  show ?thesis by (simp add: comma_semantic_total_children_def fork)
qed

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
  val checked = @{thms comma_source_cycle_ordered_physical_children
    comma_source_live_cycle_selects_unique_physical_child};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Checked source cycle physical selection" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted source cycle physical selection";
\<close>
end
