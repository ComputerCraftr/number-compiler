theory Comma_M204_N2_Child_4823
  imports Comma_Symbolic_Future_Root_00.Comma_M204_Root_00
begin

local_setup \<open>Comma_M204_Root_Shards.issue_child 4823\<close>

ML \<open>
  val checked = @{thms comma_m204_shard_child_4823_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "M204 child 4823" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "M204 child 4823"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
