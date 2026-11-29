theory Comma_Symbolic_Boundary_Raw_08
  imports Comma_Symbolic_Boundary_Raw_07.Comma_Symbolic_Boundary_Raw_07
begin

local_setup \<open>Comma_Boundary_Raw_Seed.publish "Comma_Symbolic_Boundary_Raw_08" [8]\<close>

ML \<open>
  val checked = @{thms comma_boundary_raw_rows_8};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary raw source row 8"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "boundary raw row uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "boundary raw row skips proof" else ();
\<close>
end
