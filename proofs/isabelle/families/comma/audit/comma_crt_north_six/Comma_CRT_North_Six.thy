theory Comma_CRT_North_Six
  imports Comma_CRT_Known_Full_Heads.Comma_CRT_Known_Full_Heads
begin

text \<open>Cache the north receipt independently of the zero-side compiler.
Both use the existing guarded issuer with the full physical clock.\<close>

local_setup \<open>Comma_CRT_N7_Full_Head.issue_head Comma_CRT_Source_Partition.North 6 "n6"\<close>

ML \<open>
  val checked = @{thms comma_crt_n6_full_head_binding
    comma_crt_n6_source_output_projection comma_crt_n6_changed_receipts_refused};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "north-six source receipt" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "North-six binding depends on an oracle or skipped proof";
\<close>
end
