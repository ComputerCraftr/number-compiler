theory Comma_Symbolic_B32_Base_Row_00
  imports Comma_Symbolic_B32_Base_Row_Shards.Comma_Symbolic_B32_Base_Row_Shards
    Comma_Symbolic_Sparse_Compact_Real_Candidate.Comma_Symbolic_Sparse_Compact_Real_Candidate
begin

local_setup \<open>Comma_B32_Base_Row_Shards.publish "Comma_Symbolic_B32_Base_Row_00" 0 (SOME (List.last @{thms comma_sparse_compact_real_candidate}))\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_base_row_0};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "B32 base row 0" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row 0"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
