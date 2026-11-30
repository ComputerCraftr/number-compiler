theory Comma_Symbolic_B32_Grouped_Compiler
  imports Comma_Symbolic_B32_Frontier_Extract.Comma_Symbolic_B32_Frontier_Extract
    Comma_Symbolic_B32_Bucket_Issuance.Comma_Symbolic_B32_Bucket_Issuance
begin

ML_file "grouped_row.ML"
ML_file "grouped_seed.ML"

ML \<open>
  val checked = @{thms comma_source_insert_phase_equiv comma_source_bucket_equiv
    comma_source_index_cover_from_mask};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Grouped source compiler foundations"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "grouped compiler uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "grouped compiler skips proof" else ();
\<close>
end
