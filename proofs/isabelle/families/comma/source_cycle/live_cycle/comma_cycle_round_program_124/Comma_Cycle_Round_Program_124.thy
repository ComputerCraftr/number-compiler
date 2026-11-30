theory Comma_Cycle_Round_Program_124
  imports Comma_Cycle_Round_Program_100.Comma_Cycle_Round_Program_100
    Comma_Cycle_Writer_Request_124.Comma_Cycle_Writer_Request_124
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_124}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (124+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (124+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_124_point_checked comma_cycle_round_descriptors_125_point_checked comma_cycle_round_descriptors_126_point_checked comma_cycle_round_descriptors_127_point_checked comma_cycle_round_descriptors_128_point_checked comma_cycle_round_descriptors_129_point_checked comma_cycle_round_descriptors_130_point_checked comma_cycle_round_descriptors_131_point_checked comma_cycle_round_descriptors_132_point_checked comma_cycle_round_descriptors_133_point_checked comma_cycle_round_descriptors_134_point_checked comma_cycle_round_descriptors_135_point_checked comma_cycle_round_descriptors_136_point_checked comma_cycle_round_descriptors_137_point_checked comma_cycle_round_descriptors_138_point_checked comma_cycle_round_descriptors_139_point_checked comma_cycle_round_descriptors_140_point_checked comma_cycle_round_descriptors_141_point_checked comma_cycle_round_descriptors_142_point_checked comma_cycle_round_descriptors_143_point_checked comma_cycle_round_descriptors_144_point_checked comma_cycle_round_descriptors_145_point_checked comma_cycle_round_descriptors_146_point_checked comma_cycle_round_descriptors_147_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 124"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
