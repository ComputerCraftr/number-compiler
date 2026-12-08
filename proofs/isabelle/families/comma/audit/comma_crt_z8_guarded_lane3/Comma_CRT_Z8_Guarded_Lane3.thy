theory Comma_CRT_Z8_Guarded_Lane3
  imports Comma_CRT_Z8_Guarded_Lane2.Comma_CRT_Z8_Guarded_Lane2
begin

local_setup \<open>Comma_CRT_Z8_Remaining_Lanes.issue "z8_lane3" 8\<close>

ML \<open>
  val checked = @{thms comma_crt_z8_lane3_guarded_receipt
    comma_crt_z8_lane3_changed_receipts_refused comma_crt_z8_lane0_dispatch
    comma_crt_z8_source_outcome};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Z8 lane three physical receipt, dispatch, and refusal controls" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Z8 lane three depends on an oracle or skip";
\<close>

end
