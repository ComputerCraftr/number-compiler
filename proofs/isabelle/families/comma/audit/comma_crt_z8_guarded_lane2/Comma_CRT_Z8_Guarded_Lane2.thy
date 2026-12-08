theory Comma_CRT_Z8_Guarded_Lane2
  imports Comma_CRT_Z8_Guarded_Lane1.Comma_CRT_Z8_Guarded_Lane1
begin

ML_file "crt_z8_remaining_lanes.ML"
local_setup \<open>Comma_CRT_Z8_Remaining_Lanes.issue "z8_lane2" 4\<close>

ML \<open>
  val checked = @{thms comma_crt_z8_lane2_guarded_receipt
    comma_crt_z8_lane2_changed_receipts_refused comma_crt_z8_lane0_dispatch
    comma_crt_z8_source_outcome};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Z8 lane two physical receipt, dispatch, and refusal controls" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Z8 lane two depends on an oracle or skip";
\<close>

end
