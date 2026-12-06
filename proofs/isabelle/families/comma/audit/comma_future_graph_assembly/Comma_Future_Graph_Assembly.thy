theory Comma_Future_Graph_Assembly
  imports Comma_Future_Dead_Issuer.Comma_Future_Dead_Issuer
    Comma_CRT_Terminating_Future.Comma_CRT_Terminating_Future
begin

text \<open>A local graph obligation contains the actual ordered edges and
live/dead facts. Termination is supplied by compositional child receipts; no
rank or deletion order is part of a semantic state.\<close>

definition comma_future_local_shape where
  "comma_future_local_shape states live children q \<longleftrightarrow>
    (\<forall>slot r. comma_future_edge children q slot = Some r \<longrightarrow> r \<in> states) \<and>
    (\<not> live q \<longrightarrow> (\<forall>slot r. comma_future_edge children q slot = Some r \<longrightarrow> \<not> live r)) \<and>
    (live q \<longrightarrow> (\<exists>!slot. slot < 2 \<and> (\<exists>r. live r \<and> comma_future_edge children q slot = Some r)))"

definition comma_future_local_receipt where
  "comma_future_local_receipt states live children q \<longleftrightarrow>
    comma_future_local_shape states live children q \<and>
    (\<not> live q \<longrightarrow> comma_all_branches_terminate
      (comma_future_ordered_children children) q)"

lemma comma_future_local_receipt_live:
  assumes "comma_future_local_shape states live children q" "live q"
  shows "comma_future_local_receipt states live children q"
  using assms by (simp add: comma_future_local_receipt_def)

lemma comma_future_local_receipt_dead:
  assumes "comma_future_local_shape states live children q"
    "comma_all_branches_terminate (comma_future_ordered_children children) q"
  shows "comma_future_local_receipt states live children q"
  using assms by (simp add: comma_future_local_receipt_def)

lemma comma_future_receipts_cover:
  assumes cover: "states \<subseteq> \<Union>groups"
    and receipts: "\<And>group q. group \<in> groups \<Longrightarrow> q \<in> group \<Longrightarrow>
      comma_future_local_receipt states live children q"
  shows "\<And>q. q \<in> states \<Longrightarrow> comma_future_local_receipt states live children q"
  using cover receipts by blast

lemma comma_future_receipts_structure:
  assumes receipts: "\<And>q. q \<in> states \<Longrightarrow> comma_future_local_receipt states live children q"
  shows "\<And>q slot r. q \<in> states \<Longrightarrow> comma_future_edge children q slot = Some r \<Longrightarrow> r \<in> states"
    and "\<And>q slot r. q \<in> states \<Longrightarrow> \<not> live q \<Longrightarrow>
      comma_future_edge children q slot = Some r \<Longrightarrow> \<not> live r"
    and "\<And>q. q \<in> states \<Longrightarrow> live q \<Longrightarrow>
      \<exists>!slot. slot < 2 \<and> (\<exists>r. live r \<and> comma_future_edge children q slot = Some r)"
    and "\<And>q. q \<in> states \<Longrightarrow> \<not> live q \<Longrightarrow>
      comma_all_branches_terminate (comma_future_ordered_children children) q"
  using receipts by (auto simp: comma_future_local_receipt_def comma_future_local_shape_def)

theorem comma_future_receipts_physical_future:
  fixes rows :: "nat comma_future_labeled_class_row list"
  defines "states \<equiv> comma_future_class_states (comma_future_labeled_graph_rows rows)"
    and "children \<equiv> comma_future_class_children (comma_future_labeled_graph_rows rows)"
  assumes finite: "finite states"
    and admitted: "{q. live q} \<subseteq> states"
    and cover: "states \<subseteq> \<Union>groups"
    and receipts: "\<And>group q. group \<in> groups \<Longrightarrow> q \<in> group \<Longrightarrow>
      comma_future_local_receipt states live children q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and projection: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      comma_crt_projected_head_readout summary control_reader output_reader q"
    and binding: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      comma_future_head_row_binding rows class_reader output_reader q"
  shows "comma_boundary_future_certificate
    (\<lambda>q. live (comma_future_reader_class_of class_reader q))"
proof -
  have local: "\<And>q. q \<in> states \<Longrightarrow> comma_future_local_receipt states live children q"
    by (rule comma_future_receipts_cover[OF cover receipts])
  note shape = comma_future_receipts_structure[OF local]
  have finite_rows: "finite (comma_future_class_states (comma_future_labeled_graph_rows rows))"
    by (rule finite[unfolded states_def])
  have admitted_rows: "{q. live q} \<subseteq> comma_future_class_states (comma_future_labeled_graph_rows rows)"
    by (rule admitted[unfolded states_def])
  note closed_rows = shape(1)[unfolded states_def children_def]
  have dead_rows: "\<And>q slot r. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow>
    q \<notin> {q. live q} \<Longrightarrow>
    comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r \<Longrightarrow>
    r \<notin> {q. live q}"
    by (simp only: mem_Collect_eq; rule shape(2)[unfolded states_def children_def])
  have live_rows: "\<And>q. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow>
    q \<in> {q. live q} \<Longrightarrow> \<exists>!slot. slot < 2 \<and> (\<exists>r\<in>{q. live q}.
      comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r)"
    by (simp only: Bex_def mem_Collect_eq; rule shape(3)[unfolded states_def children_def])
  have terminated_rows: "\<And>q. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow>
    q \<notin> {q. live q} \<Longrightarrow> comma_all_branches_terminate
      (comma_future_ordered_children (comma_future_class_children (comma_future_labeled_graph_rows rows))) q"
    by (simp only: mem_Collect_eq; rule shape(4)[unfolded states_def children_def])
  have future: "comma_boundary_future_certificate
    (\<lambda>q. comma_future_reader_class_of class_reader q \<in> {q. live q})"
  proof (rule comma_crt_terminating_physical_future[where live="{q. live q}"
      and rows=rows and summary=summary and control_reader=control_reader
      and output_reader=output_reader and class_reader=class_reader])
    show "finite (comma_future_class_states (comma_future_labeled_graph_rows rows))"
      by (rule finite_rows)
    show "{q. live q} \<subseteq> comma_future_class_states (comma_future_labeled_graph_rows rows)"
      by (rule admitted_rows)
    show "\<And>q slot r. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow>
      comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r \<Longrightarrow>
      r \<in> comma_future_class_states (comma_future_labeled_graph_rows rows)"
      by (rule closed_rows)
    show "\<And>q slot r. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow>
      q \<notin> {q. live q} \<Longrightarrow>
      comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r \<Longrightarrow>
      r \<notin> {q. live q}"
      by (rule dead_rows)
    show "\<And>q. q \<in> {q. live q} \<Longrightarrow> \<exists>!slot. slot < 2 \<and> (\<exists>r\<in>{q. live q}.
        comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r)"
    proof -
      fix q assume in_live: "q \<in> {q. live q}"
      have in_states: "q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows)"
        by (rule subsetD[OF admitted_rows in_live])
      show "\<exists>!slot. slot < 2 \<and> (\<exists>r\<in>{q. live q}.
        comma_future_edge (comma_future_class_children (comma_future_labeled_graph_rows rows)) q slot = Some r)"
        by (rule live_rows[OF in_states in_live])
    qed
    show "\<And>q. q \<in> comma_future_class_states (comma_future_labeled_graph_rows rows) \<Longrightarrow>
      q \<notin> {q. live q} \<Longrightarrow> comma_all_branches_terminate
        (comma_future_ordered_children (comma_future_class_children (comma_future_labeled_graph_rows rows))) q"
      by (rule terminated_rows)
    show "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)" by (rule checked)
    show "\<And>q. comma_boundary_valid q \<Longrightarrow>
      comma_crt_projected_head_readout summary control_reader output_reader q"
      by (rule projection)
    show "\<And>q. comma_boundary_valid q \<Longrightarrow>
      comma_future_head_row_binding rows class_reader output_reader q"
      by (rule binding)
  qed
  show ?thesis using future by (simp only: mem_Collect_eq)
qed

ML_file "crt_future_graph_assembly.ML"

ML \<open>
  val checked = @{thms comma_future_local_receipt_live comma_future_local_receipt_dead
    comma_future_receipts_cover comma_future_receipts_structure
    comma_future_receipts_physical_future};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "source-indexed Future graph receipt assembly" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Future graph receipt assembly uses an oracle or skipped proof";
\<close>
end
