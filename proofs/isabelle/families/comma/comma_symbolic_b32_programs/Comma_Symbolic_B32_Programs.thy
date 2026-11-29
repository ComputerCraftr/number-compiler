theory Comma_Symbolic_B32_Programs
  imports Comma_Symbolic_B32_Filter.Comma_Symbolic_B32_Filter
begin

text \<open>The 46 source classes are constructed from the checked offset,
period, and core tables. The constructor proves every complete class-to-program
equality before publishing it for the guarded row producer.\<close>

ML_file "source_program_table.ML"
local_setup \<open>Comma_Guarded_Source_Programs.publish\<close>

ML \<open>
  val checked = @{thms comma_guarded_source_programs};
  val _ = if length checked = 46 then () else error "source program table is incomplete";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Guarded source program table"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "source program table depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "source program table contains skipped proofs" else ();
\<close>
end
