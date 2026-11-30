theory Comma_Cycle_Round_Program_292
  imports Comma_Cycle_Round_Program_268.Comma_Cycle_Round_Program_268
    Comma_Cycle_Writer_Request_292.Comma_Cycle_Writer_Request_292
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_292}
    val _ = if length facts = 16 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (292+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (292+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_292_point_checked comma_cycle_round_descriptors_293_point_checked comma_cycle_round_descriptors_294_point_checked comma_cycle_round_descriptors_295_point_checked comma_cycle_round_descriptors_296_point_checked comma_cycle_round_descriptors_297_point_checked comma_cycle_round_descriptors_298_point_checked comma_cycle_round_descriptors_299_point_checked comma_cycle_round_descriptors_300_point_checked comma_cycle_round_descriptors_301_point_checked comma_cycle_round_descriptors_302_point_checked comma_cycle_round_descriptors_303_point_checked comma_cycle_round_descriptors_304_point_checked comma_cycle_round_descriptors_305_point_checked comma_cycle_round_descriptors_306_point_checked comma_cycle_round_descriptors_307_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 292"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
