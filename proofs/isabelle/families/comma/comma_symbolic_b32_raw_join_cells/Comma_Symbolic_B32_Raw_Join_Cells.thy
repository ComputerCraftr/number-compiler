theory Comma_Symbolic_B32_Raw_Join_Cells
  imports Comma_Symbolic_B32_Row_Profile.Comma_Symbolic_B32_Row_Profile
    Comma_Symbolic_Sparse_Insert_Prefix.Comma_Symbolic_Sparse_Insert_Prefix
begin

text \<open>The exact list join distributes over source cells. Singleton
receivers are issued separately and assembled in their original order.\<close>

lemma comma_guarded_decade_join_append:
  "comma_guarded_decade_join n (left @ right) receiver =
    comma_guarded_decade_join n left receiver @ comma_guarded_decade_join n right receiver"
  by (simp add: comma_guarded_decade_join_def map_append concat_append)

lemma comma_guarded_decade_join_cons_single:
  "comma_guarded_decade_join n (cell#rest) receiver =
    comma_guarded_decade_join n [cell] receiver @ comma_guarded_decade_join n rest receiver"
  using comma_guarded_decade_join_append[of n "[cell]" rest receiver] by simp

ML_file "raw_join_cells.ML"

ML \<open>
  val checked = @{thms comma_guarded_decade_join_append comma_guarded_decade_join_cons_single
    comma_sparse_receiver_cons comma_sparse_receiver_nil comma_sparse_join_live comma_sparse_join_invalid
    comma_sparse_full_join_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact raw cell join foundations"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "raw cell join foundations use oracle or skipped proof";
\<close>
end
