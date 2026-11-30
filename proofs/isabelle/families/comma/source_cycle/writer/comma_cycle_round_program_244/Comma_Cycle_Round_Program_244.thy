theory Comma_Cycle_Round_Program_244
  imports Comma_Cycle_Round_Program_220.Comma_Cycle_Round_Program_220
    Comma_Cycle_Writer_Request_244.Comma_Cycle_Writer_Request_244
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_244}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (244+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (244+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_244_point_checked comma_cycle_round_descriptors_245_point_checked comma_cycle_round_descriptors_246_point_checked comma_cycle_round_descriptors_247_point_checked comma_cycle_round_descriptors_248_point_checked comma_cycle_round_descriptors_249_point_checked comma_cycle_round_descriptors_250_point_checked comma_cycle_round_descriptors_251_point_checked comma_cycle_round_descriptors_252_point_checked comma_cycle_round_descriptors_253_point_checked comma_cycle_round_descriptors_254_point_checked comma_cycle_round_descriptors_255_point_checked comma_cycle_round_descriptors_256_point_checked comma_cycle_round_descriptors_257_point_checked comma_cycle_round_descriptors_258_point_checked comma_cycle_round_descriptors_259_point_checked comma_cycle_round_descriptors_260_point_checked comma_cycle_round_descriptors_261_point_checked comma_cycle_round_descriptors_262_point_checked comma_cycle_round_descriptors_263_point_checked comma_cycle_round_descriptors_264_point_checked comma_cycle_round_descriptors_265_point_checked comma_cycle_round_descriptors_266_point_checked comma_cycle_round_descriptors_267_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 244"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
