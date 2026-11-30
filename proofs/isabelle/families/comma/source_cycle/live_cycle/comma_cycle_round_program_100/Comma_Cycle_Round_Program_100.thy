theory Comma_Cycle_Round_Program_100
  imports Comma_Cycle_Round_Program_076.Comma_Cycle_Round_Program_076
    Comma_Cycle_Writer_Request_100.Comma_Cycle_Writer_Request_100
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_100}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (100+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (100+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_100_point_checked comma_cycle_round_descriptors_101_point_checked comma_cycle_round_descriptors_102_point_checked comma_cycle_round_descriptors_103_point_checked comma_cycle_round_descriptors_104_point_checked comma_cycle_round_descriptors_105_point_checked comma_cycle_round_descriptors_106_point_checked comma_cycle_round_descriptors_107_point_checked comma_cycle_round_descriptors_108_point_checked comma_cycle_round_descriptors_109_point_checked comma_cycle_round_descriptors_110_point_checked comma_cycle_round_descriptors_111_point_checked comma_cycle_round_descriptors_112_point_checked comma_cycle_round_descriptors_113_point_checked comma_cycle_round_descriptors_114_point_checked comma_cycle_round_descriptors_115_point_checked comma_cycle_round_descriptors_116_point_checked comma_cycle_round_descriptors_117_point_checked comma_cycle_round_descriptors_118_point_checked comma_cycle_round_descriptors_119_point_checked comma_cycle_round_descriptors_120_point_checked comma_cycle_round_descriptors_121_point_checked comma_cycle_round_descriptors_122_point_checked comma_cycle_round_descriptors_123_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 100"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
