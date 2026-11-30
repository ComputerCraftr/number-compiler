theory Comma_Cycle_Round_Program_172
  imports Comma_Cycle_Round_Program_148.Comma_Cycle_Round_Program_148
    Comma_Cycle_Writer_Request_172.Comma_Cycle_Writer_Request_172
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_172}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (172+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (172+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_172_point_checked comma_cycle_round_descriptors_173_point_checked comma_cycle_round_descriptors_174_point_checked comma_cycle_round_descriptors_175_point_checked comma_cycle_round_descriptors_176_point_checked comma_cycle_round_descriptors_177_point_checked comma_cycle_round_descriptors_178_point_checked comma_cycle_round_descriptors_179_point_checked comma_cycle_round_descriptors_180_point_checked comma_cycle_round_descriptors_181_point_checked comma_cycle_round_descriptors_182_point_checked comma_cycle_round_descriptors_183_point_checked comma_cycle_round_descriptors_184_point_checked comma_cycle_round_descriptors_185_point_checked comma_cycle_round_descriptors_186_point_checked comma_cycle_round_descriptors_187_point_checked comma_cycle_round_descriptors_188_point_checked comma_cycle_round_descriptors_189_point_checked comma_cycle_round_descriptors_190_point_checked comma_cycle_round_descriptors_191_point_checked comma_cycle_round_descriptors_192_point_checked comma_cycle_round_descriptors_193_point_checked comma_cycle_round_descriptors_194_point_checked comma_cycle_round_descriptors_195_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 172"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
