theory Comma_M204_Root_01
  imports Comma_Symbolic_Future_N2_Child_4914.Comma_M204_N2_Child_4914
begin

local_setup \<open>Comma_M204_Root_Shards.issue_index 1\<close>

ML \<open>
  val checked = @{thms comma_m204_root_receipt_01_checked};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "M204 root 01" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "M204 root 01"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
