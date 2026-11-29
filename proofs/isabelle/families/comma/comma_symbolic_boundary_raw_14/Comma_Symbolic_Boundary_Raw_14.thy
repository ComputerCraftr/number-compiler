theory Comma_Symbolic_Boundary_Raw_14
  imports Comma_Symbolic_Boundary_Raw_13.Comma_Symbolic_Boundary_Raw_13
begin

local_setup \<open>Comma_Boundary_Raw_Seed.publish "Comma_Symbolic_Boundary_Raw_14" [14]\<close>

ML \<open>
  val checked = @{thms comma_boundary_raw_rows_14};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary raw source row 14"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "boundary raw row uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "boundary raw row skips proof" else ();
\<close>
end
