theory Comma_Symbolic_B32_Base_Row_04
  imports Comma_Symbolic_B32_Base_Row_03.Comma_Symbolic_B32_Base_Row_03
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish "Comma_Symbolic_B32_Base_Row_04" 4 NONE\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_4};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 base row 4" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row 4"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
