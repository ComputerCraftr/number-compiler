theory Comma_Symbolic_B32_Base_Row_01
  imports Comma_Symbolic_B32_Base_Row_00.Comma_Symbolic_B32_Base_Row_00
    Comma_Symbolic_B32_Base_Row_One_Pilot.Comma_Symbolic_B32_Base_Row_One_Pilot
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish "Comma_Symbolic_B32_Base_Row_01" 1 (SOME @{thm comma_guarded_b32_base_row_1})\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_1};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 base row 1" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row 1"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
