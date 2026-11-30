theory Comma_Symbolic_Source_Live_Cycle_Issuer
  imports Comma_Symbolic_Source_Live_Cycle_Candidate.Comma_Symbolic_Source_Live_Cycle_Candidate
    Comma_Symbolic_Source_Point_Issuer.Comma_Symbolic_Source_Point_Issuer
begin

ML_file "cycle_issuer.ML"

ML \<open>
  val checked = @{thms comma_source_live_cycle_candidate_shape comma_source_point_trace.fork
    comma_source_point_trace.landmine comma_source_point_trace.cross};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source cycle issuer foundations"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
