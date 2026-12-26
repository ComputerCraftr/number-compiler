theory Comma_CRT_Zero_Six
  imports Comma_CRT_North_Six.Comma_CRT_North_Six
begin

local_setup \<open>Comma_CRT_N7_Full_Head.issue_head Comma_CRT_Source_Partition.Zero 6 "z6"\<close>

ML \<open>
  val checked = @{thms comma_crt_z6_full_head_binding
    comma_crt_z6_source_output_projection comma_crt_z6_changed_receipts_refused};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "zero-six source receipt" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Zero-six binding depends on an oracle or skipped proof";
\<close>
end
