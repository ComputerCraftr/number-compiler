theory Comma_P5_Competing_Trace_Protocol
  imports Comma_Symbolic_Source_Point_Issuer.Comma_Symbolic_Source_Point_Issuer
begin

text \<open>Proposals are untrusted. Each emitted source action is proved by the
source point issuer and compared with its complete expected proposition.
This packet does not assert graph closure or rejection.\<close>

ML_file "p5_competing_trace_protocol.ML"

ML \<open>
  val checked = @{thms comma_source_point_trace_phase comma_source_point_trace_first_step
    comma_source_point_checked_probes};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 competing trace source authority"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
