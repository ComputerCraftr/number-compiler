theory Comma_Cycle_Round_Program_308
  imports Comma_Cycle_Round_Program_292.Comma_Cycle_Round_Program_292
    Comma_Cycle_Writer_Request_308.Comma_Cycle_Writer_Request_308
begin

local_setup \<open>fn lthy =>
  let
    val facts = @{thms comma_cycle_writer_requests_batch_308}
    val _ = if length facts = 6 then () else error "Incomplete checked cycle request batch"
    fun issue (offset,fact) theory =
      Comma_Round_Program_Compiler.publish fact
        ("comma_cycle_round_descriptors_" ^ Int.toString (308+offset))
        ("comma_cycle_round_programs_" ^ Int.toString (308+offset)) theory
  in fold issue (map_index I facts) lthy end\<close>

ML \<open>
  val checked = @{thms comma_cycle_round_descriptors_308_point_checked comma_cycle_round_descriptors_309_point_checked comma_cycle_round_descriptors_310_point_checked comma_cycle_round_descriptors_311_point_checked comma_cycle_round_descriptors_312_point_checked comma_cycle_round_descriptors_313_point_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled cycle point batch 308"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
