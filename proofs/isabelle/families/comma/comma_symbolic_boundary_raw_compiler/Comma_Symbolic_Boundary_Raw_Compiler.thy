theory Comma_Symbolic_Boundary_Raw_Compiler
  imports Comma_Symbolic_Boundary_Raw_Branches.Comma_Symbolic_Boundary_Raw_Branches
    Comma_Symbolic_Near_Source.Comma_Source_Class_Iteration
begin

ML_file "boundary_raw_row.ML"
ML_file "boundary_raw_seed.ML"

ML \<open>
  val checked = @{thms comma_boundary_raw_round_branches comma_boundary_raw_branch_goto
    comma_boundary_raw_branch_exit comma_boundary_raw_branch_fork
    comma_boundary_raw_branch_landmine comma_boundary_raw_branch_invalid};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary raw issuer foundations"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "boundary issuer uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "boundary issuer skips proof" else ();
\<close>
end
