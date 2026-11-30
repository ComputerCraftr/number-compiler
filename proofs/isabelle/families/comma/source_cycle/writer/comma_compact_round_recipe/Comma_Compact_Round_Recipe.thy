theory Comma_Compact_Round_Recipe
  imports Comma_Round_Program_Compiler.Comma_Round_Program_Compiler
begin

text \<open>The shared encoder accepts exact closed native facts and preserves
source order. Omitted source, Next and Cross fields are checked before output.
This diagnostic encoder does not itself admit a runtime artifact.\<close>

ML_file "compact_round_recipe.ML"

ML \<open>
  val checked = @{thms comma_n2_auto_round_descriptors comma_n2_auto_round_programs};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compact recipe inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
