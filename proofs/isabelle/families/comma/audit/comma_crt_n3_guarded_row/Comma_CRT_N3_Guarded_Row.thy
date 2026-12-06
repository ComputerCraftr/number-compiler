theory Comma_CRT_N3_Guarded_Row
  imports Comma_CRT_N3_Row_Join.Comma_CRT_N3_Row_Join
begin

text \<open>The same checked class row serves a rectangle of exact CRT clocks.
Both receiving selectors are checked in physical order over that rectangle.\<close>

lemma comma_crt_n3_guarded_control_from_reads:
  assumes "read (comma_summary_clock_of (p mod 924)) = Some
    (comma_crt_chart_projection p
      (comma_summary_chart_control p (comma_finite_initial (Comma_N,3,p))))"
    and "read (comma_summary_clock_of p) =
      Some (Comma_Summary_Stop (Comma_Terminal_Fork 5))"
  shows "comma_crt_chart_projection p
    (comma_summary_chart_control p (comma_finite_initial (Comma_N,3,p))) =
      Comma_Summary_Stop (Comma_Terminal_Fork 5)"
  using assms by (simp add: comma_summary_clock_924)

ML_file "crt_n3_guarded_row.ML"
local_setup \<open>Comma_CRT_N3_Guarded_Row.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_n3_class_eight_guarded};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "multi-clock N3 physical Future row" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Multi-clock physical Future row depends on an oracle or skip";
\<close>

end
