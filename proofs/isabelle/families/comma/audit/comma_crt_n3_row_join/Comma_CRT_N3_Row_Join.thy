theory Comma_CRT_N3_Row_Join
  imports Comma_CRT_Physical_Fork_Ports.Comma_CRT_Physical_Fork_Ports
    Comma_Future_Dead_Issuer.Comma_Future_Dead_Issuer
begin

text \<open>The source control, selected parent and ordered child reads are
separate kernel facts. This lemma combines them without treating proposal
row numbers as physical authority. It applies only to a checked phase.\<close>

lemma comma_crt_n3_row_from_checked_ports:
  fixes rows :: "nat comma_future_labeled_class_row list"
  assumes source: "comma_crt_projected_head_readout summary
      (comma_crt_source_control_reader controls) (comma_crt_source_output_reader summary controls)
      (Comma_N,3,p)"
    and control: "comma_crt_chart_projection p
      (comma_summary_chart_control p (comma_finite_initial (Comma_N,3,p))) =
      Comma_Summary_Stop (Comma_Terminal_Fork 5)"
    and parent: "class_reader Comma_N 3 (comma_summary_clock_of p) = Some cid"
    and north: "class_reader Comma_N 5 (comma_summary_clock_of p) = Some n"
    and zero: "class_reader Comma_Z 5 (comma_summary_clock_of p) = Some z"
    and label_read: "comma_future_labeled_output_lookup rows cid = Some (0,Comma_Terminal_Fork 5)"
    and slots: "comma_future_class_children (comma_future_labeled_graph_rows rows) cid =
      (Some n,Some z)"
  shows "comma_future_head_row_binding rows class_reader
    (comma_crt_source_output_reader summary controls) (Comma_N,3,p)"
  using assms
  by (auto simp: comma_future_head_row_binding_def comma_crt_projected_head_readout_def
    comma_crt_boundary_summary.simps comma_summary_outcome.simps comma_crt_unshifted_physical_read)

lemma comma_crt_n3_checked_slots:
  assumes "comma_future_class_lookup rows cid = Some (live,ports)"
  shows "comma_future_class_children rows cid = ports"
  using assms by (simp add: comma_future_class_children_def)

ML_file "crt_n3_row_join.ML"
local_setup \<open>Comma_CRT_N3_Row_Join.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_n3_checked_class_rows
    comma_crt_n3_physical_ordered_class_images};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "N3 physical class row join and swap refusals" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "N3 row join uses an oracle or skipped proof";
\<close>
end
