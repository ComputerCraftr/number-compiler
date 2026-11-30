theory Comma_Cycle_Round_Program_052
  imports Comma_Cycle_Round_Program_028.Comma_Cycle_Round_Program_028
    Comma_Cycle_Writer_Request_052.Comma_Cycle_Writer_Request_052
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_052}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (52+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (52+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_52_point_checked comma_cycle_round_descriptors_53_point_checked comma_cycle_round_descriptors_54_point_checked comma_cycle_round_descriptors_55_point_checked comma_cycle_round_descriptors_56_point_checked comma_cycle_round_descriptors_57_point_checked comma_cycle_round_descriptors_58_point_checked comma_cycle_round_descriptors_59_point_checked comma_cycle_round_descriptors_60_point_checked comma_cycle_round_descriptors_61_point_checked comma_cycle_round_descriptors_62_point_checked comma_cycle_round_descriptors_63_point_checked comma_cycle_round_descriptors_64_point_checked comma_cycle_round_descriptors_65_point_checked comma_cycle_round_descriptors_66_point_checked comma_cycle_round_descriptors_67_point_checked comma_cycle_round_descriptors_68_point_checked comma_cycle_round_descriptors_69_point_checked comma_cycle_round_descriptors_70_point_checked comma_cycle_round_descriptors_71_point_checked comma_cycle_round_descriptors_72_point_checked comma_cycle_round_descriptors_73_point_checked comma_cycle_round_descriptors_74_point_checked comma_cycle_round_descriptors_75_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 052"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
