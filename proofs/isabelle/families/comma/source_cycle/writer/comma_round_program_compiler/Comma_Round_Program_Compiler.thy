theory Comma_Round_Program_Compiler
  imports Comma_Finite_Sector_Program.Comma_Finite_Sector_Program
    Comma_Cycle_Writer_Request_Literal.Comma_Cycle_Writer_Request_Literal
    Comma_Compiled_Round_Contract.Comma_Compiled_Round_Contract
begin

text \<open>A checked literal round request may be compiled from the same
finite chart controls as its source receipt. No literal occurrence walk or
independently supplied terminal is accepted.\<close>

ML_file "round_program_compiler.ML"

local_setup \<open>Comma_Round_Program_Compiler.publish @{thm comma_n2_issued_literal_round_requests}
  "comma_n2_auto_round_descriptors" "comma_n2_auto_round_programs"\<close>

ML \<open>
  val checked = @{thms comma_n2_auto_round_descriptors comma_n2_auto_round_programs
    comma_n2_auto_round_descriptors_checked comma_n2_auto_round_descriptors_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual source round program compiler"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
