theory Comma_CRT_Z7_Full_Head
  imports Comma_CRT_N7_Full_Head.Comma_CRT_N7_Full_Head
begin

text \<open>The same source-owned issuer checks the zero-seven head independently.\<close>

local_setup \<open>Comma_CRT_N7_Full_Head.issue_head Comma_CRT_Source_Partition.Zero 7 "z7"\<close>

ML \<open>
  val checked = @{thms comma_crt_z7_full_head_binding comma_crt_z7_source_output_projection
    comma_crt_z7_changed_receipts_refused};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Z7 full-head binding" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Z7 full-head binding uses an oracle or skipped proof";
\<close>
end
