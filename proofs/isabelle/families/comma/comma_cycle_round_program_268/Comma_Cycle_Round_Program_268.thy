theory Comma_Cycle_Round_Program_268
  imports Comma_Cycle_Round_Program_244.Comma_Cycle_Round_Program_244
    Comma_Cycle_Writer_Request_268.Comma_Cycle_Writer_Request_268
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_268}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (268+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (268+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_268_point_checked comma_cycle_round_descriptors_269_point_checked comma_cycle_round_descriptors_270_point_checked comma_cycle_round_descriptors_271_point_checked comma_cycle_round_descriptors_272_point_checked comma_cycle_round_descriptors_273_point_checked comma_cycle_round_descriptors_274_point_checked comma_cycle_round_descriptors_275_point_checked comma_cycle_round_descriptors_276_point_checked comma_cycle_round_descriptors_277_point_checked comma_cycle_round_descriptors_278_point_checked comma_cycle_round_descriptors_279_point_checked comma_cycle_round_descriptors_280_point_checked comma_cycle_round_descriptors_281_point_checked comma_cycle_round_descriptors_282_point_checked comma_cycle_round_descriptors_283_point_checked comma_cycle_round_descriptors_284_point_checked comma_cycle_round_descriptors_285_point_checked comma_cycle_round_descriptors_286_point_checked comma_cycle_round_descriptors_287_point_checked comma_cycle_round_descriptors_288_point_checked comma_cycle_round_descriptors_289_point_checked comma_cycle_round_descriptors_290_point_checked comma_cycle_round_descriptors_291_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 268"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
