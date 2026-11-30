theory Comma_Symbolic_B32_Base_Row_28
  imports Comma_Symbolic_B32_Base_Row_27.Comma_Symbolic_B32_Base_Row_27
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish "Comma_Symbolic_B32_Base_Row_28" 28 NONE\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_28};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 base row 28" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row 28"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
