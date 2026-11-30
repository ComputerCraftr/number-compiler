theory Comma_Symbolic_B32_Level_0
  imports Comma_Symbolic_B32_Base_Row_45.Comma_Symbolic_B32_Base_Row_45
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish_level "Comma_Symbolic_B32_Level_0"\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level_0};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 level 0" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 level 0"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_level_0};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Concrete source dyadic level 0" checked;
\<close>

end
