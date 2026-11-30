theory Comma_P5_Competing_Trace_Protocol
  imports Comma_Symbolic_Source_Point_Issuer.Comma_Symbolic_Source_Point_Issuer
begin

text \<open>Proposals are untrusted. Each emitted source action is proved by the
source point issuer and compared with its complete expected proposition.
This packet does not assert graph closure or rejection.\<close>

ML_file "p5_competing_trace_protocol.ML"
end
