theory Comma_Symbolic_B32_Base_Row_Shards
  imports Comma_Symbolic_B32_Seed_Portfolio.Comma_Symbolic_B32_Seed_Portfolio
    Comma_Symbolic_B32_Base_Row_Issuer.Comma_Symbolic_B32_Base_Row_Issuer
begin

text \<open>Each row compaction receives its own session budget. The final
level-zero theorem assembles the exact ordered receipts without replaying any
row compaction.\<close>

ML_file "base_row_shards.ML"
ML \<open>
  val checked = @{thms comma_guarded_b32_seed_level_zero comma_sparse_levels.simps};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row shard foundations"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "B32 base row shard foundations uses oracle or skipped proof";
\<close>

end
