theory Comma_CRT_Source_Indexed_Transport
  imports Comma_Future_Class_Receiver.Comma_Future_Class_Receiver
begin

text \<open>A single authenticated physical head is transported to its
indexed complete label, live flag and ordered children. The statement is
uniform in the head and its physical phase; it does not assert that every
registered source partition has already discharged its binding.\<close>

theorem comma_crt_indexed_physical_head_transport:
  fixes payloads :: "comma_future_indexed_action_payload list"
  assumes valid: "comma_boundary_valid q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and projection: "comma_crt_projected_head_readout summary control_reader output_reader q"
    and binding: "comma_future_head_row_binding (comma_future_indexed_action_rows payloads)
      class_reader output_reader q"
  defines "cid \<equiv> comma_future_reader_class_of class_reader q"
  shows "cid < length payloads"
    "comma_future_reader_output_at output_reader q = Some (fst (payloads ! cid))"
    "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid =
      Some (snd (payloads ! cid))"
    "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children q) =
      comma_future_ordered_children (\<lambda>_. snd (snd (payloads ! cid))) cid"
proof -
  note action = comma_crt_projected_head_class_action[OF valid checked projection binding]
  have present: "comma_future_reader_output_at output_reader q \<noteq> None"
    using binding by (cases q; auto simp: comma_future_head_row_binding_def
      comma_future_reader_output_at_def split: prod.splits)
  have bound: "cid < length payloads"
    using action(3) present by (auto simp: cid_def comma_crt_indexed_labeled_output_lookup split: if_splits)
  show "cid < length payloads" by (rule bound)
  show "comma_future_reader_output_at output_reader q = Some (fst (payloads ! cid))"
    using action(3) bound by (simp add: cid_def comma_crt_indexed_labeled_output_lookup)
  show "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid =
      Some (snd (payloads ! cid))"
    using bound by (simp add: comma_crt_indexed_action_class_lookup)
  show "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children q) =
      comma_future_ordered_children (\<lambda>_. snd (snd (payloads ! cid))) cid"
  proof (rule trans[OF action(4)])
    have slots: "comma_future_class_children
        (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid =
        snd (snd (payloads ! cid))"
      using bound by (simp add: comma_future_class_children_def
        comma_crt_indexed_action_class_lookup split: prod.splits)
    show "comma_future_ordered_children
        (comma_future_class_children (comma_future_labeled_graph_rows
          (comma_future_indexed_action_rows payloads)))
        (comma_future_reader_class_of class_reader q) =
        comma_future_ordered_children (\<lambda>_. snd (snd (payloads ! cid))) cid"
      unfolding comma_future_ordered_children_def
      by (rule arg_cong[where f="\<lambda>edges. List.map_filter edges [0,1]"],
          rule ext, simp only: cid_def[symmetric] comma_future_edge_def slots)
  qed
qed

text \<open>Historical class numbers are local keys. If two authenticated
physical phases have the same historical key but different full labels, a
function of that historical key alone cannot recover the new class. This is
a conditional obstruction; it does not authenticate a proposed example.\<close>

lemma comma_historical_key_needs_source_phase:
  assumes valid: "comma_boundary_valid q1" "comma_boundary_valid q2"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and projections: "comma_crt_projected_head_readout summary control_reader output_reader q1"
      "comma_crt_projected_head_readout summary control_reader output_reader q2"
    and bindings: "comma_future_head_row_binding rows class_reader output_reader q1"
      "comma_future_head_row_binding rows class_reader output_reader q2"
    and same: "historical q1 = historical q2"
    and distinct: "comma_future_reader_output_at output_reader q1 \<noteq>
      comma_future_reader_output_at output_reader q2"
  shows "\<not> (\<exists>translate. comma_future_reader_class_of class_reader q1 = translate (historical q1) \<and>
    comma_future_reader_class_of class_reader q2 = translate (historical q2))"
proof
  assume "\<exists>translate. comma_future_reader_class_of class_reader q1 = translate (historical q1) \<and>
    comma_future_reader_class_of class_reader q2 = translate (historical q2)"
  then have classes: "comma_future_reader_class_of class_reader q1 =
      comma_future_reader_class_of class_reader q2" using same by auto
  note first = comma_crt_projected_head_class_action(3)[OF valid(1) checked projections(1) bindings(1)]
  note second = comma_crt_projected_head_class_action(3)[OF valid(2) checked projections(2) bindings(2)]
  show False using first second classes distinct by simp
qed

ML \<open>
  val checked = @{thms comma_crt_indexed_physical_head_transport comma_historical_key_needs_source_phase};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted source-indexed transport";
\<close>

end
