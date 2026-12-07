theory Comma_CRT_N3_Crossed_Output
  imports Comma_CRT_Future_Head_Outcomes.Comma_CRT_Future_Head_Outcomes
    Comma_CRT_Source_Head_Projection.Comma_CRT_Source_Head_Projection
begin

text \<open>A checked physical crossing reads its receiving offset on the
next clock. Changing the receiving clock may change the terminal even
when the physical crossing selects the same offset.\<close>

lemma comma_crt_crossed_source_output:
  assumes projection: "comma_crt_projected_head_readout summary control output (kind,digit,p)"
    and crossing: "comma_crt_chart_projection p
      (comma_summary_chart_control p (comma_finite_initial (kind,digit,p))) =
      Comma_Summary_Cross offset"
    and receiving: "summary (comma_summary_clock_next (comma_summary_clock_of p)) offset =
      (h,t)"
  shows "output kind digit (comma_summary_clock_of p) = Some (Suc h,t)"
  using assms by (auto simp: comma_crt_projected_head_readout_def Let_def)

ML_file "crt_n3_crossed_output.ML"
local_setup \<open>Comma_CRT_N3_Crossed_Output.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_n3_crossed_outputs};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "north-three shifted physical outputs" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Shifted physical outputs depend on an oracle or skipped proof";
\<close>

end
