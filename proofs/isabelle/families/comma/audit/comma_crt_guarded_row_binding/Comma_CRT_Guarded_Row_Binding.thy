theory Comma_CRT_Guarded_Row_Binding
  imports Comma_Future_Class_Receiver.Comma_Future_Class_Receiver
    Comma_CRT_Guarded_Laws.Comma_CRT_Guarded_Laws
begin

text \<open>The selected current reader is separate from the fixed ordered receiving
reader. Replacing a selector on one guard does not modify future reads.\<close>

definition comma_crt_guarded_row_receipt where
  "comma_crt_guarded_row_receipt rows selector receiving output kind digit clock \<longleftrightarrow>
    (\<exists>cid height terminal.
      selector clock = Some cid \<and>
      output kind digit clock = Some (height,terminal) \<and>
      comma_future_labeled_output_lookup rows cid = Some (height,terminal) \<and>
      (case comma_summary_outcome height terminal of
        Comma_Landmine_At _ \<Rightarrow>
          comma_future_class_children (comma_future_labeled_graph_rows rows) cid = (None,None)
      | Comma_Fork_At a delta \<Rightarrow> (\<exists>north zero.
          receiving Comma_N a (comma_crt_shifted_clock (int delta) clock) = Some north \<and>
          receiving Comma_Z a (comma_crt_shifted_clock (int delta) clock) = Some zero \<and>
          comma_future_class_children (comma_future_labeled_graph_rows rows) cid =
            (Some north,Some zero))))"

lemma comma_crt_guarded_row_replace_selector:
  assumes "selector c = replacement c"
    "comma_crt_guarded_row_receipt rows replacement receiving output kind digit c"
  shows "comma_crt_guarded_row_receipt rows selector receiving output kind digit c"
  using assms by (simp only: comma_crt_guarded_row_receipt_def)

lemma comma_crt_guarded_row_binding:
  assumes current: "selector (comma_summary_clock_of phase) =
      receiving kind digit (comma_summary_clock_of phase)"
    and receipt: "comma_crt_guarded_row_receipt rows selector receiving output kind digit
      (comma_summary_clock_of phase)"
  shows "comma_future_head_row_binding rows receiving output (kind,digit,phase)"
  using assms by (simp add: comma_crt_guarded_row_receipt_def comma_future_head_row_binding_def; blast)

lemma comma_crt_guarded_row_landmine:
  assumes "selector c = Some cid" "output kind digit c = Some (height,Comma_Terminal_Landmine)"
    "comma_future_labeled_output_lookup rows cid = Some (height,Comma_Terminal_Landmine)"
    "comma_future_class_children (comma_future_labeled_graph_rows rows) cid = (None,None)"
  shows "comma_crt_guarded_row_receipt rows selector receiving output kind digit c"
  using assms by (auto simp: comma_crt_guarded_row_receipt_def comma_summary_outcome.simps)

lemma comma_crt_guarded_row_fork:
  assumes "selector c = Some cid" "output kind digit c = Some (height,Comma_Terminal_Fork a)"
    "comma_future_labeled_output_lookup rows cid = Some (height,Comma_Terminal_Fork a)"
    "receiving Comma_N a (comma_crt_shifted_clock (int height) c) = Some n"
    "receiving Comma_Z a (comma_crt_shifted_clock (int height) c) = Some z"
    "comma_future_class_children (comma_future_labeled_graph_rows rows) cid = (Some n,Some z)"
  shows "comma_crt_guarded_row_receipt rows selector receiving output kind digit c"
  using assms by (auto simp: comma_crt_guarded_row_receipt_def comma_summary_outcome.simps)

text \<open>Guard cofactoring uses comma_crt_guarded_join_list on the whole receipt,
with receiving fixed in the property. No coordinatewise union is introduced.\<close>

lemma comma_crt_same_head_moved_clock_refused:
  fixes c d :: comma_summary_clock
  assumes "c \<noteq> d"
  shows "(\<lambda>_ _ x. if x = c then Some (1::nat) else Some 2) kind digit c = Some 1 \<and>
    (\<lambda>_ _ x. if x = c then Some (1::nat) else Some 2) kind digit d \<noteq> Some 1"
  using assms by simp

lemma comma_crt_guarded_ordered_swap_refused:
  assumes "receiving Comma_N a c = Some n" "receiving Comma_Z a c = Some z" "n \<noteq> z"
  shows "\<not> (receiving Comma_N a c = Some z \<and> receiving Comma_Z a c = Some n)"
  using assms by auto

ML \<open>
  val checked = @{thms comma_crt_guarded_row_replace_selector comma_crt_guarded_row_binding
    comma_crt_guarded_row_landmine comma_crt_guarded_row_fork
    comma_crt_same_head_moved_clock_refused comma_crt_guarded_ordered_swap_refused};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "guarded row binding" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Guarded row binding uses an oracle or skipped proof";
\<close>
end
