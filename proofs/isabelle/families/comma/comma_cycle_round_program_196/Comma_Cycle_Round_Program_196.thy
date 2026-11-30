theory Comma_Cycle_Round_Program_196
  imports Comma_Cycle_Round_Program_172.Comma_Cycle_Round_Program_172
    Comma_Cycle_Writer_Request_196.Comma_Cycle_Writer_Request_196
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_196}
    val _ = if length facts = 24 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (196+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (196+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_196_point_checked comma_cycle_round_descriptors_197_point_checked comma_cycle_round_descriptors_198_point_checked comma_cycle_round_descriptors_199_point_checked comma_cycle_round_descriptors_200_point_checked comma_cycle_round_descriptors_201_point_checked comma_cycle_round_descriptors_202_point_checked comma_cycle_round_descriptors_203_point_checked comma_cycle_round_descriptors_204_point_checked comma_cycle_round_descriptors_205_point_checked comma_cycle_round_descriptors_206_point_checked comma_cycle_round_descriptors_207_point_checked comma_cycle_round_descriptors_208_point_checked comma_cycle_round_descriptors_209_point_checked comma_cycle_round_descriptors_210_point_checked comma_cycle_round_descriptors_211_point_checked comma_cycle_round_descriptors_212_point_checked comma_cycle_round_descriptors_213_point_checked comma_cycle_round_descriptors_214_point_checked comma_cycle_round_descriptors_215_point_checked comma_cycle_round_descriptors_216_point_checked comma_cycle_round_descriptors_217_point_checked comma_cycle_round_descriptors_218_point_checked comma_cycle_round_descriptors_219_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 196"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
