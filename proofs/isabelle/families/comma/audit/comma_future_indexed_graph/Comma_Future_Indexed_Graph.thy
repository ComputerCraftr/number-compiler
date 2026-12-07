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

lemma comma_future_indexed_group_scope_bound:
  fixes payloads :: "comma_future_indexed_action_payload list"
    and states scope left right :: "nat set"
  assumes states_exact:
      "states = {..<length payloads}"
    and left_members: "left \<subseteq> states"
    and right_members: "right \<subseteq> states"
    and covered: "scope \<subseteq> left \<union> right"
  shows "scope \<subseteq> {..<length payloads}"
  using states_exact left_members right_members covered by blast

lemma comma_future_indexed_group_receipts_merge:
  fixes states left right scope :: "nat set"
    and live :: "nat \<Rightarrow> bool"
    and children :: "nat \<Rightarrow> nat option \<times> nat option"
  assumes covered: "scope \<subseteq> left \<union> right"
    and left_receipts: "\<And>q. q \<in> left \<Longrightarrow>
      comma_future_local_receipt states live children q"
    and right_receipts: "\<And>q. q \<in> right \<Longrightarrow>
      comma_future_local_receipt states live children q"
  shows "\<And>q. q \<in> scope \<Longrightarrow>
    comma_future_local_receipt states live children q"
  using covered left_receipts right_receipts by blast

ML_file "crt_future_indexed_graph.ML"
ML_file "crt_future_indexed_graph_smoke.ML"
local_setup \<open>Comma_Future_Indexed_Graph_Smoke.issue\<close>

ML \<open>
  val checked = @{thms comma_future_indexed_dead_component
    comma_future_indexed_graph_states comma_future_indexed_graph_live_in_range
    comma_future_group_edges_closed comma_future_indexed_group_scope_bound
    comma_future_indexed_group_receipts_merge};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "indexed Future dead component" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Indexed Future graph depends on an oracle or skipped proof";
\<close>
end
