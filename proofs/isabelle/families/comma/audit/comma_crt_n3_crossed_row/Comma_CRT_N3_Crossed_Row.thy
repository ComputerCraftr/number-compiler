theory Comma_CRT_N3_Crossed_Row
  imports Comma_CRT_N3_Crossed_Output.Comma_CRT_N3_Crossed_Output
    Comma_CRT_N3_Row_Join.Comma_CRT_N3_Row_Join
    Comma_Future_Dead_1905.Comma_Future_Dead_1905
begin

text \<open>The source output fixes the shift before either receiving class
is read. The checked class row must preserve the exact label and the ordered
north and zero ports.\<close>

lemma comma_crt_n3_shifted_fork_row:
  fixes rows :: "nat comma_future_labeled_class_row list"
  assumes parent: "class_reader Comma_N 3 (comma_summary_clock_of p) = Some cid"
    and physical: "output_reader Comma_N 3 (comma_summary_clock_of p) =
      Some (h,Comma_Terminal_Fork a)"
    and label_read: "comma_future_labeled_output_lookup rows cid = Some (h,Comma_Terminal_Fork a)"
    and north: "class_reader Comma_N a (comma_crt_shifted_clock (int h) (comma_summary_clock_of p)) = Some n"
    and zero: "class_reader Comma_Z a (comma_crt_shifted_clock (int h) (comma_summary_clock_of p)) = Some z"
    and slots: "comma_future_class_children (comma_future_labeled_graph_rows rows) cid =
      (Some n,Some z)"
  shows "comma_future_head_row_binding rows class_reader output_reader (Comma_N,3,p)"
  using assms by (auto simp: comma_future_head_row_binding_def comma_summary_outcome.simps)

lemma comma_crt_n3_crossed_shift_one:
  "int (1 :: nat) = (1 :: int)" by simp

ML_file "crt_n3_crossed_row.ML"
local_setup \<open>Comma_CRT_N3_Crossed_Row.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_n3_crossed_class_row};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "shifted N3 physical Future row" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Shifted N3 Future row depends on an oracle or skipped proof";
\<close>

end
