theory Comma_Source20_Round_Programs
  imports Comma_Round_Program_Compiler.Comma_Round_Program_Compiler
    Comma_Source20_Prelude_Round_Requests.Comma_Source20_Prelude_Round_Requests
begin

text \<open>The six source20 prelude rounds are compiled from their exact
checked request theorem. Their final Fork control remains separately checked;
this does not publish an artifact or assert runtime equivalence.\<close>

local_setup \<open>Comma_Round_Program_Compiler.publish @{thm comma_source20_issued_prelude_round_requests}
  "comma_source20_auto_round_descriptors" "comma_source20_auto_round_programs"\<close>

lemma comma_source20_round_program_terminal:
  "comma_decisive_endpoint_round 10 (Comma_Entry 1 0 47) = Comma_Round_Fork 2 0"
  by (rule comma_source20_prelude_round_controls(6))

ML \<open>
  val checked = @{thms comma_source20_auto_round_descriptors comma_source20_auto_round_programs
    comma_source20_round_program_terminal};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 finite round programs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
