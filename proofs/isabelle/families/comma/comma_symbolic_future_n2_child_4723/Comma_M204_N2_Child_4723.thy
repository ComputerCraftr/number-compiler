theory Comma_M204_N2_Child_4723
  imports Comma_Symbolic_Future_Root_Shard_Core.Comma_M204_Root_Shard_Core
begin

local_setup \<open>Comma_M204_Root_Shards.issue_child 4723\<close>

ML \<open>
  val checked = @{thms comma_m204_shard_child_4723_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "M204 child 4723" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "M204 child 4723"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
