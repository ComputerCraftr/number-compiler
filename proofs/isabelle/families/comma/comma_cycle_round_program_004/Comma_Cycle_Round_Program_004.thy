theory Comma_Cycle_Round_Program_004
  imports Comma_Cycle_Round_Program_000.Comma_Cycle_Round_Program_000
    Comma_Cycle_Writer_Request_004.Comma_Cycle_Writer_Request_004
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_004}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (4+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (4+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_4_point_checked comma_cycle_round_descriptors_5_point_checked comma_cycle_round_descriptors_6_point_checked comma_cycle_round_descriptors_7_point_checked comma_cycle_round_descriptors_8_point_checked comma_cycle_round_descriptors_9_point_checked comma_cycle_round_descriptors_10_point_checked comma_cycle_round_descriptors_11_point_checked comma_cycle_round_descriptors_12_point_checked comma_cycle_round_descriptors_13_point_checked comma_cycle_round_descriptors_14_point_checked comma_cycle_round_descriptors_15_point_checked comma_cycle_round_descriptors_16_point_checked comma_cycle_round_descriptors_17_point_checked comma_cycle_round_descriptors_18_point_checked comma_cycle_round_descriptors_19_point_checked comma_cycle_round_descriptors_20_point_checked comma_cycle_round_descriptors_21_point_checked comma_cycle_round_descriptors_22_point_checked comma_cycle_round_descriptors_23_point_checked comma_cycle_round_descriptors_24_point_checked comma_cycle_round_descriptors_25_point_checked comma_cycle_round_descriptors_26_point_checked comma_cycle_round_descriptors_27_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 004"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
