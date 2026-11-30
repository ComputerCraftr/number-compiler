theory Comma_Symbolic_B32_Base_Row_Issuer
  imports Comma_Symbolic_Sparse_Insert_Prefix.Comma_Symbolic_Sparse_Insert_Prefix
begin

ML_file "base_row_issuer.ML"
ML \<open>
  val checked = @{thms comma_sparse_insert_absent_prefix comma_sparse_insert_first_match_value comma_sparse_foldr_applied_nil comma_sparse_foldr_applied_cons};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 base row issuer foundations"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "B32 base row issuer foundations uses oracle or skipped proof";
\<close>

end
