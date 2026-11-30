theory Comma_Symbolic_B32_Base_Row_12
  imports Comma_Symbolic_B32_Base_Row_11.Comma_Symbolic_B32_Base_Row_11
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish "Comma_Symbolic_B32_Base_Row_12" 12 NONE\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_12};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 base row 12" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row 12"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
