theory Comma_P5_Genuine_Trace_Protocol
  imports Comma_Symbolic_Source_Point_Issuer.Comma_Symbolic_Source_Point_Issuer
begin

text \<open>Untrusted entry proposals are accepted only after the actual source
point issuer produces an exact, closed first-stop trace. Root classification
and physical liveness are separate obligations.\<close>

ML_file "p5_genuine_trace_protocol.ML"

ML \<open>
  val checked = @{thms comma_source_point_trace_first_step comma_source_point_trace_physical};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 trace protocol inputs" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 trace protocol inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
