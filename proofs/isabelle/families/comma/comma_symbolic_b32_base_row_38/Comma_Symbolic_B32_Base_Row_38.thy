theory Comma_Symbolic_B32_Base_Row_38
  imports Comma_Symbolic_B32_Base_Row_37.Comma_Symbolic_B32_Base_Row_37
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish "Comma_Symbolic_B32_Base_Row_38" 38 NONE\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_38};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 base row 38" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row 38"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
