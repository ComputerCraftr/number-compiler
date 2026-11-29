theory Comma_Symbolic_Boundary_Raw_Row
  imports Comma_Symbolic_Boundary_Raw_Compiler.Comma_Symbolic_Boundary_Raw_Compiler
begin

text \<open>The first boundary program is the checked N2 source constructor.
Its literal raw row preserves physical crossing offsets, Forks and Landmines.\<close>

local_setup \<open>Comma_Boundary_Raw_Seed.publish "Comma_Symbolic_Boundary_Raw_Row" [0]\<close>

ML \<open>
  val checked = @{thms comma_boundary_source_programs comma_boundary_n2_raw_rows};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 boundary raw source row"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "boundary raw row uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "boundary raw row skips proof" else ();
\<close>
end
