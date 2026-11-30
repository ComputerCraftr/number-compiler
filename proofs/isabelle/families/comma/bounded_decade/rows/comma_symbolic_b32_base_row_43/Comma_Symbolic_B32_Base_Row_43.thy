theory Comma_Symbolic_B32_Base_Row_43
  imports Comma_Symbolic_B32_Base_Row_42.Comma_Symbolic_B32_Base_Row_42
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish "Comma_Symbolic_B32_Base_Row_43" 43 NONE\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_43};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 base row 43" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row 43"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
