theory Comma_Source_Cycle_Compiled_Writer
  imports Comma_Cycle_Round_Program_308.Comma_Cycle_Round_Program_308
    Comma_Cycle_Writer_Request_Assembly.Comma_Cycle_Writer_Request_Assembly
    Comma_Source20_Round_Programs.Comma_Source20_Round_Programs
    Comma_Compact_Round_Recipe.Comma_Compact_Round_Recipe
begin

definition comma_source_cycle_compiled_writer_claim :: bool where
  "comma_source_cycle_compiled_writer_claim \<longleftrightarrow> (\<exists>requests cycle prelude.
    comma_cycle_writer_lists_checked comma_source_live_cycle_candidate requests \<and>
    list_all2 comma_compiled_point_checked requests cycle \<and>
    comma_compiled_point_checked
      (comma_point_round_requests 5 (Comma_Entry 1 0 3) 5) prelude)"

lemma comma_compiled_writer_claim_from_evidence:
  assumes "comma_cycle_writer_lists_checked comma_source_live_cycle_candidate requests"
    and "list_all2 comma_compiled_point_checked requests cycle"
    and "comma_compiled_point_checked (comma_point_round_requests 5 (Comma_Entry 1 0 3) 5) prelude"
  shows "comma_source_cycle_compiled_writer_claim"
  using assms by (auto simp: comma_source_cycle_compiled_writer_claim_def)

ML_file "cycle_compiled_writer_assembly.ML"

local_setup \<open>Comma_Source_Cycle_Compiled_Writer_Assembly.publish\<close>

ML \<open>
  val checked = @{thms comma_source_cycle_compiled_writer_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Complete source-cycle compiled writer"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
