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

lemma comma_future_indexed_interval_payload_bound:
  fixes payloads :: "'a list"
    and lower upper :: nat
  assumes upper: "upper \<le> length payloads"
  shows "{lower..<upper} \<subseteq> {..<length payloads}"
  using upper by auto

lemma comma_future_indexed_interval_state_bound:
  fixes payloads :: "comma_future_indexed_action_payload list"
    and states :: "nat set"
    and lower upper :: nat
  assumes states_exact: "states = {..<length payloads}"
    and payload_bound: "{lower..<upper} \<subseteq> {..<length payloads}"
  shows "{lower..<upper} \<subseteq> states"
  using states_exact payload_bound by blast

lemma comma_future_indexed_interval_receipt_single:
  fixes lower upper :: nat and receipt :: "nat \<Rightarrow> bool"
  assumes "upper = lower + 1" "receipt lower"
  shows "\<And>q. q \<in> {lower..<upper} \<Longrightarrow> receipt q"
  using assms by (auto simp: atLeastLessThan_iff; arith)

lemma comma_future_indexed_interval_receipts_merge:
  fixes lower middle upper :: nat
    and receipt :: "nat \<Rightarrow> bool"
  assumes left_endpoint: "lower \<le> middle"
    and right_endpoint: "middle \<le> upper"
    and left_receipts: "\<And>q. q \<in> {lower..<middle} \<Longrightarrow> receipt q"
    and right_receipts: "\<And>q. q \<in> {middle..<upper} \<Longrightarrow> receipt q"
  shows "\<And>q. q \<in> {lower..<upper} \<Longrightarrow> receipt q"
proof -
  fix q
  assume in_range: "q \<in> {lower..<upper}"
  show "receipt q"
  proof (cases "q < middle")
    case True
    have "q \<in> {lower..<middle}"
      using in_range left_endpoint True by auto
    then show ?thesis by (rule left_receipts)
  next
    case False
    have middle_le: "middle \<le> q"
      using False by simp
    have "q \<in> {middle..<upper}"
      using in_range right_endpoint middle_le by auto
    then show ?thesis by (rule right_receipts)
  qed
qed

lemma comma_future_indexed_receipts_set_transport:
  fixes left right :: "'a set"
    and receipt :: "'a \<Rightarrow> bool"
  assumes sets: "left = right"
    and right_receipts: "\<And>q. q \<in> right \<Longrightarrow> receipt q"
  shows "\<And>q. q \<in> left \<Longrightarrow> receipt q"
  using sets right_receipts by blast

ML_file "crt_future_indexed_graph.ML"
ML_file "crt_future_indexed_graph_smoke.ML"
local_setup \<open>Comma_Future_Indexed_Graph_Smoke.issue\<close>

ML \<open>
  val checked = @{thms comma_future_indexed_dead_component
    comma_future_indexed_graph_states comma_future_indexed_graph_live_in_range
    comma_future_group_edges_closed comma_future_indexed_group_scope_bound
    comma_future_indexed_group_receipts_merge
    comma_future_indexed_interval_payload_bound
    comma_future_indexed_interval_state_bound
    comma_future_indexed_interval_receipt_single
    comma_future_indexed_interval_receipts_merge
    comma_future_indexed_receipts_set_transport};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "indexed Future dead component" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Indexed Future graph depends on an oracle or skipped proof";
\<close>
end
