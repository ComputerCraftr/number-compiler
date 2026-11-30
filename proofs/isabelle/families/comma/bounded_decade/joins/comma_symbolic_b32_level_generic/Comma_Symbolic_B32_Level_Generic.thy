theory Comma_Symbolic_B32_Level_Generic
  imports Comma_Symbolic_B32_Level1_Assembly.Comma_Symbolic_B32_Level1_Assembly
begin

ML_file "level_generic.ML"

ML \<open>
  val checked = @{thms comma_guarded_b32_level_1};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Generic sparse level predecessor"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
