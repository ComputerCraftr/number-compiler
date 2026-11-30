theory Comma_Cycle_Round_Program_220
  imports Comma_Cycle_Round_Program_196.Comma_Cycle_Round_Program_196
    Comma_Cycle_Writer_Request_220.Comma_Cycle_Writer_Request_220
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_220}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (220+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (220+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_220_point_checked comma_cycle_round_descriptors_221_point_checked comma_cycle_round_descriptors_222_point_checked comma_cycle_round_descriptors_223_point_checked comma_cycle_round_descriptors_224_point_checked comma_cycle_round_descriptors_225_point_checked comma_cycle_round_descriptors_226_point_checked comma_cycle_round_descriptors_227_point_checked comma_cycle_round_descriptors_228_point_checked comma_cycle_round_descriptors_229_point_checked comma_cycle_round_descriptors_230_point_checked comma_cycle_round_descriptors_231_point_checked comma_cycle_round_descriptors_232_point_checked comma_cycle_round_descriptors_233_point_checked comma_cycle_round_descriptors_234_point_checked comma_cycle_round_descriptors_235_point_checked comma_cycle_round_descriptors_236_point_checked comma_cycle_round_descriptors_237_point_checked comma_cycle_round_descriptors_238_point_checked comma_cycle_round_descriptors_239_point_checked comma_cycle_round_descriptors_240_point_checked comma_cycle_round_descriptors_241_point_checked comma_cycle_round_descriptors_242_point_checked comma_cycle_round_descriptors_243_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 220"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
