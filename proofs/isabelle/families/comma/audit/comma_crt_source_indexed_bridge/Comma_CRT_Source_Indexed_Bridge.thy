theory Comma_CRT_Source_Indexed_Bridge
  imports Comma_CRT_Source_Head_Projection.Comma_CRT_Source_Head_Projection
    Comma_CRT_Source_Indexed_Transport.Comma_CRT_Source_Indexed_Transport
begin

text \<open>The source control grammar already covers every valid boundary
head and physical phase. This bridge consumes its actual source projection;
the indexed row binding is still required for the chosen head. Neither that
binding nor a closed Future certificate follows from first-control coverage.\<close>

theorem comma_crt_registered_source_indexed_transport:
  fixes payloads :: "comma_future_indexed_action_payload list"
  assumes valid: "comma_boundary_valid q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and binding: "comma_future_head_row_binding (comma_future_indexed_action_rows payloads)
      class_reader (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"
  shows "comma_future_reader_class_of class_reader q < length payloads"
    "comma_future_reader_output_at
        (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q =
      Some (fst (payloads ! comma_future_reader_class_of class_reader q))"
    "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads))
      (comma_future_reader_class_of class_reader q) =
      Some (snd (payloads ! comma_future_reader_class_of class_reader q))"
    "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children q) =
      comma_future_ordered_children
        (\<lambda>_. snd (snd (payloads ! comma_future_reader_class_of class_reader q)))
        (comma_future_reader_class_of class_reader q)"
proof -
  have projection: "comma_crt_projected_head_readout summary
      (comma_crt_source_control_reader comma_crt_checked_head_controls)
      (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"
    by (rule comma_crt_source_head_projection[OF valid])
  show "comma_future_reader_class_of class_reader q < length payloads"
    by (rule comma_crt_indexed_physical_head_transport(1)[OF valid checked projection binding]; simp)
  show "comma_future_reader_output_at
        (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q =
      Some (fst (payloads ! comma_future_reader_class_of class_reader q))"
    by (rule comma_crt_indexed_physical_head_transport(2)[OF valid checked projection binding]; simp)
  show "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads))
      (comma_future_reader_class_of class_reader q) =
      Some (snd (payloads ! comma_future_reader_class_of class_reader q))"
    by (rule comma_crt_indexed_physical_head_transport(3)[OF valid checked projection binding]; simp)
  show "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children q) =
      comma_future_ordered_children
        (\<lambda>_. snd (snd (payloads ! comma_future_reader_class_of class_reader q)))
        (comma_future_reader_class_of class_reader q)"
    by (rule comma_crt_indexed_physical_head_transport(4)[OF valid checked projection binding]; simp)
qed

ML \<open>
  val checked = @{thms comma_crt_registered_source_indexed_transport};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "registered source to indexed future" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted registered indexed source bridge";
\<close>

end
