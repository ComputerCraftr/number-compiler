theory Comma_Cycle_Round_Program_076
  imports Comma_Cycle_Round_Program_052.Comma_Cycle_Round_Program_052
    Comma_Cycle_Writer_Request_076.Comma_Cycle_Writer_Request_076
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_076}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (76+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (76+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_76_point_checked comma_cycle_round_descriptors_77_point_checked comma_cycle_round_descriptors_78_point_checked comma_cycle_round_descriptors_79_point_checked comma_cycle_round_descriptors_80_point_checked comma_cycle_round_descriptors_81_point_checked comma_cycle_round_descriptors_82_point_checked comma_cycle_round_descriptors_83_point_checked comma_cycle_round_descriptors_84_point_checked comma_cycle_round_descriptors_85_point_checked comma_cycle_round_descriptors_86_point_checked comma_cycle_round_descriptors_87_point_checked comma_cycle_round_descriptors_88_point_checked comma_cycle_round_descriptors_89_point_checked comma_cycle_round_descriptors_90_point_checked comma_cycle_round_descriptors_91_point_checked comma_cycle_round_descriptors_92_point_checked comma_cycle_round_descriptors_93_point_checked comma_cycle_round_descriptors_94_point_checked comma_cycle_round_descriptors_95_point_checked comma_cycle_round_descriptors_96_point_checked comma_cycle_round_descriptors_97_point_checked comma_cycle_round_descriptors_98_point_checked comma_cycle_round_descriptors_99_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 076"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
