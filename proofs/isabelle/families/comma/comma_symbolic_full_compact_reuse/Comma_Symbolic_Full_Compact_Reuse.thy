theory Comma_Symbolic_Full_Compact_Reuse
  imports Comma_Symbolic_Sparse_Compact_Disjoint.Comma_Symbolic_Sparse_Compact_Disjoint
    Comma_Symbolic_Full_Source_Seed_Vector.Comma_Symbolic_Full_Source_Seed_Vector
begin

ML_file "full_compact_reuse.ML"

ML \<open>
  val checked = @{thms comma_sparse_bad_stop_labels_disjoint comma_sparse_compact_disjoint_append};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full compact reuse foundations"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "full compact reuse foundations use oracle or skipped proof";
\<close>
end
