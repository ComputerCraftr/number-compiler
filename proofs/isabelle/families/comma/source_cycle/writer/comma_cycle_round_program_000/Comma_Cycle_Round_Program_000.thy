theory Comma_Cycle_Round_Program_000
  imports Comma_Round_Program_Compiler.Comma_Round_Program_Compiler
    Comma_Cycle_Writer_Request_Batch.Comma_Cycle_Writer_Request_Batch
begin

text \<open>Compile the first four checked cycle request lists. Batch and row
identities are explicit; later source cycle rows use the same checked driver.\<close>

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_000}
    val _ = if length facts = 4 then () else error "Expected four checked cycle request lists"
    fun issue (index,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString index)
        ("comma_cycle_round_programs_" ^ Int.toString index) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_0 comma_cycle_round_programs_0
    comma_cycle_round_descriptors_1 comma_cycle_round_programs_1
    comma_cycle_round_descriptors_2 comma_cycle_round_programs_2
    comma_cycle_round_descriptors_3 comma_cycle_round_programs_3};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Checked cycle round program batch"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
