theory Comma_CRT_Class_Zero_Isolate
  imports Comma_CRT_Head_N2_Lane.Comma_CRT_Head_N2_Lane
    Comma_Future_Class_Receiver.Comma_Future_Class_Receiver
begin

text \<open>This small scope checks the actual first class row without invoking
the complete ordered-class graph checker. The separate N2 source theorem is
retained as the physical admission ancestor for the same proposal input.
This is an isolate, not a replacement for complete graph closure.\<close>

lemma comma_crt_n2_stop_semantics_from_projection:
  assumes phase: "r < 924"
    and projection: "comma_crt_chart_projection r
      (comma_summary_chart_control r (comma_finite_initial (Comma_N,2,r))) =
        Comma_Summary_Stop Comma_Terminal_Landmine"
  shows "comma_boundary_summary_semantics (Comma_N,2,r) (Comma_Landmine_At 0)"
proof -
  have valid: "comma_boundary_valid (Comma_N,2,r)"
    using phase by (simp add: comma_boundary_valid_def)
  obtain count source_position event where close:
    "comma_round_close r (comma_finite_initial (Comma_N,2,r)) =
      (count,source_position,event)"
    by (cases "comma_round_close r (comma_finite_initial (Comma_N,2,r))") auto
  have chart: "comma_summary_chart_control r (comma_finite_initial (Comma_N,2,r)) = event"
    by (simp only: comma_summary_chart_control_refines close snd_conv)
  have terminal: "event = Comma_Round_Landmine 0"
  proof (cases event)
    case (Comma_Round_Fork a delta)
    then show ?thesis using projection chart
      by (cases delta)
        (simp_all add: comma_crt_chart_projection_def comma_decade_decode.simps
          comma_project_summary_control.simps)
  next
    case (Comma_Round_Landmine delta)
    then show ?thesis using projection chart
      by (cases delta)
        (simp_all add: comma_crt_chart_projection_def comma_decade_decode.simps
          comma_project_summary_control.simps)
  next
    case (Comma_Round_Cross target)
    then show ?thesis using projection chart
      by (cases target)
        (auto simp: comma_crt_chart_projection_def comma_decade_decode.simps
          comma_project_summary_control.simps split: if_splits)
  next
    case Comma_Round_Invalid
    then show ?thesis using projection chart
      by (simp add: comma_crt_chart_projection_def comma_decade_decode.simps
        comma_project_summary_control.simps)
  qed
  show ?thesis
    using valid close terminal
    by (simp add: comma_boundary_summary_semantics_def comma_finite_initial_def)
qed

ML_file "../comma_crt_ordered_real_future/crt_future_class_graph_verifier.ML"
ML_file "crt_class_zero_isolate.ML"

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
    val proofs = Comma_CRT_Class_Zero_Isolate.run ctxt proposal
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_class_zero_isolate",[]),proofs) lthy) end
\<close>

local_setup \<open>fn lthy =>
  let
    val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
    val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
    val (proofs,updated) = Comma_CRT_Class_Zero_Isolate.indexed_graph_bridge lthy proposal
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_class_indexed_bridge",[]),proofs) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_class_zero_isolate comma_crt_class_indexed_bridge};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "N2 class-zero and indexed graph isolate" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "N2 class-zero/indexed graph isolate depends on an oracle or skipped proof";
\<close>

end
