theory Comma_Cycle_Round_Program_028
  imports Comma_Cycle_Round_Program_004.Comma_Cycle_Round_Program_004
    Comma_Cycle_Writer_Request_028.Comma_Cycle_Writer_Request_028
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_028}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (28+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (28+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_28_point_checked comma_cycle_round_descriptors_29_point_checked comma_cycle_round_descriptors_30_point_checked comma_cycle_round_descriptors_31_point_checked comma_cycle_round_descriptors_32_point_checked comma_cycle_round_descriptors_33_point_checked comma_cycle_round_descriptors_34_point_checked comma_cycle_round_descriptors_35_point_checked comma_cycle_round_descriptors_36_point_checked comma_cycle_round_descriptors_37_point_checked comma_cycle_round_descriptors_38_point_checked comma_cycle_round_descriptors_39_point_checked comma_cycle_round_descriptors_40_point_checked comma_cycle_round_descriptors_41_point_checked comma_cycle_round_descriptors_42_point_checked comma_cycle_round_descriptors_43_point_checked comma_cycle_round_descriptors_44_point_checked comma_cycle_round_descriptors_45_point_checked comma_cycle_round_descriptors_46_point_checked comma_cycle_round_descriptors_47_point_checked comma_cycle_round_descriptors_48_point_checked comma_cycle_round_descriptors_49_point_checked comma_cycle_round_descriptors_50_point_checked comma_cycle_round_descriptors_51_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 028"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
