theory Comma_Future_Indexed_Graph
  imports Comma_CRT_Indexed_Future_Payloads.Comma_CRT_Indexed_Future_Payloads
    Comma_Future_Graph_Assembly.Comma_Future_Graph_Assembly
begin

text \<open>One bounded scoped adapter projects each checked indexed class
payload into graph receipts. The table remains source-bound and untrusted
until each demanded row is checked.\<close>

lemma comma_future_indexed_graph_states:
  "comma_future_class_states
     (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) =
   {..<length payloads}"
  by (auto simp: comma_future_class_states_def comma_future_labeled_graph_rows_def
    comma_future_indexed_action_rows_def comma_future_indexed_action_row_def)

definition comma_future_indexed_graph_live where
  "comma_future_indexed_graph_live payloads cid \<longleftrightarrow>
    (case comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid
     of None \<Rightarrow> False | Some (flag,slots) \<Rightarrow> flag)"

lemma comma_future_indexed_graph_live_in_range:
  "{cid. comma_future_indexed_graph_live payloads cid} \<subseteq>
    comma_future_class_states
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads))"
  by (auto simp: comma_future_indexed_graph_states comma_future_indexed_graph_live_def
    comma_crt_indexed_action_class_lookup split: if_splits)

lemma comma_future_group_edges_closed:
  fixes group :: "'a set"
  assumes targets: "\<And>q. q \<in> group \<Longrightarrow>
      set (comma_future_ordered_children children q) \<subseteq> group"
    and source: "q \<in> group"
    and edge: "comma_future_edge children q slot = Some r"
  shows "r \<in> group"
proof -
  have bound: "slot < 2"
    using edge by (auto simp: comma_future_edge_def split: if_splits)
  have "r \<in> set (comma_future_ordered_children children q)"
    by (rule comma_future_ordered_children_member[THEN iffD2]) (use bound edge in blast)
  then show ?thesis using targets[OF source] by blast
qed

ML_file "crt_future_indexed_graph.ML"
ML_file "crt_future_indexed_graph_smoke.ML"
local_setup \<open>Comma_Future_Indexed_Graph_Smoke.issue\<close>

ML \<open>
  val checked = @{thms comma_future_indexed_dead_component
    comma_future_indexed_graph_states comma_future_indexed_graph_live_in_range
    comma_future_group_edges_closed};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "indexed Future dead component" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Indexed Future graph depends on an oracle or skipped proof";
\<close>
end
