theory Comma_M204_Root_00
  imports Comma_Symbolic_Future_N2_Child_4814.Comma_M204_N2_Child_4814
begin

local_setup \<open>Comma_M204_Root_Shards.issue_index 0\<close>

ML \<open>
  val checked = @{thms comma_m204_root_receipt_00_checked};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "M204 root 00" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "M204 root 00"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
