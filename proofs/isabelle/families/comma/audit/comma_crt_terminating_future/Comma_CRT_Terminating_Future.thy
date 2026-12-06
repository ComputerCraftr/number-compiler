theory Comma_CRT_Terminating_Future
  imports Comma_Future_Termination_Bridge.Comma_Future_Termination_Bridge
    Comma_Future_Class_Receiver.Comma_Future_Class_Receiver
begin

text \<open>The physical head receipts transport the complete response to a
checked class action, and the child termination receipts discharge the
losing branches of the Future certificate.\<close>

theorem comma_crt_terminating_physical_future:
  assumes finite: "finite (comma_future_class_states (comma_future_labeled_graph_rows rows))"
    and admitted: "live \<subseteq> comma_future_class_states (comma_future_labeled_graph_rows rows)"
    and closed: "\<And>q slot r. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow>
      comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r \<Longrightarrow>
      r \<in> comma_future_class_states (comma_future_labeled_graph_rows rows)"
    and dead_closed: "\<And>q slot r. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow> q \<notin> live \<Longrightarrow>
      comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r \<Longrightarrow> r \<notin> live"
    and one_live: "\<And>q. q \<in> live \<Longrightarrow> \<exists>!slot. slot < 2 \<and> (\<exists>r\<in>live.
      comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r)"
    and terminated: "\<And>q. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow> q \<notin> live \<Longrightarrow>
      comma_all_branches_terminate (comma_future_ordered_children (comma_future_class_children (comma_future_labeled_graph_rows rows))) q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary) (comma_graph_summary_terminal summary)"
    and projection: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_crt_projected_head_readout summary control_reader output_reader q"
    and binding: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_future_head_row_binding rows class_reader output_reader q"
  shows "comma_boundary_future_certificate (\<lambda>q. comma_future_reader_class_of class_reader q \<in> live)"
proof (rule comma_terminating_graph_physical_future
    [OF finite admitted closed dead_closed one_live terminated])
  fix q assume valid: "comma_boundary_valid q"
  note action = comma_crt_projected_head_class_action
    [OF valid checked projection[OF valid] binding[OF valid]]
  show "comma_future_reader_class_of class_reader q \<in>
      comma_future_class_states (comma_future_labeled_graph_rows rows)"
    by (rule action(2))
  show "comma_semantic_macro_defined q" by (rule action(1))
  show "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children q) =
      comma_future_ordered_children (comma_future_class_children (comma_future_labeled_graph_rows rows))
        (comma_future_reader_class_of class_reader q)"
    by (rule action(4))
qed

ML \<open>
  val checked = @{thms comma_crt_terminating_physical_future};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Terminating CRT Future"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
    checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Terminating CRT Future depends on an oracle or skipped proof";
\<close>

end
