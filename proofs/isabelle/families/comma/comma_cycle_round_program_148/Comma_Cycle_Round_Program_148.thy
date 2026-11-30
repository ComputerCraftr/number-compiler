theory Comma_Cycle_Round_Program_148
  imports Comma_Cycle_Round_Program_124.Comma_Cycle_Round_Program_124
    Comma_Cycle_Writer_Request_148.Comma_Cycle_Writer_Request_148
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_148}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (148+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (148+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_148_point_checked comma_cycle_round_descriptors_149_point_checked comma_cycle_round_descriptors_150_point_checked comma_cycle_round_descriptors_151_point_checked comma_cycle_round_descriptors_152_point_checked comma_cycle_round_descriptors_153_point_checked comma_cycle_round_descriptors_154_point_checked comma_cycle_round_descriptors_155_point_checked comma_cycle_round_descriptors_156_point_checked comma_cycle_round_descriptors_157_point_checked comma_cycle_round_descriptors_158_point_checked comma_cycle_round_descriptors_159_point_checked comma_cycle_round_descriptors_160_point_checked comma_cycle_round_descriptors_161_point_checked comma_cycle_round_descriptors_162_point_checked comma_cycle_round_descriptors_163_point_checked comma_cycle_round_descriptors_164_point_checked comma_cycle_round_descriptors_165_point_checked comma_cycle_round_descriptors_166_point_checked comma_cycle_round_descriptors_167_point_checked comma_cycle_round_descriptors_168_point_checked comma_cycle_round_descriptors_169_point_checked comma_cycle_round_descriptors_170_point_checked comma_cycle_round_descriptors_171_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 148"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
