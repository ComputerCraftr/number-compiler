theory Comma_CRT_N8_Lane0
  imports Comma_CRT_Z7_Full_Head.Comma_CRT_Z7_Full_Head
begin

text \<open>One exact source guard of the north-eight selector; no phase replay.\<close>

local_setup \<open>Comma_CRT_N7_Full_Head.issue_scope Comma_CRT_Source_Partition.North 8 "n8_lane0"
  [1,7,127,2047]\<close>

ML \<open>
  val checked = @{thms comma_crt_n8_lane0_guarded_receipt comma_crt_n8_lane0_changed_receipts_refused};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "N8 guarded lane 0" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "N8 guarded lane uses an oracle or skipped proof";
\<close>
end
