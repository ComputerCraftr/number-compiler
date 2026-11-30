theory Comma_Symbolic_Source_Point_Issuer
  imports Comma_Symbolic_Source_Point_Compiler.Comma_Symbolic_Source_Point_Compiler
begin

text \<open>Construct source trace proofs from concrete point programs. A
repeated crossing request is rejected. The successful crossing count comes
from exact source controls followed by the first terminal.\<close>

ML_file "point_trace_issuer.ML"

local_setup \<open>fn lthy =>
  let
    val issuer = Comma_Source_Point_Trace_Issuer.make (Local_Theory.target_of lthy)
      "Comma_Symbolic_Source_Point_Issuer"
    val (_, _, zero7) = #issue issuer 7 (false, 7, 12)
    val (_, _, north7) = #issue issuer 8 (true, 7, 12)
    val (_, next) = Local_Theory.note ((Binding.name "comma_source_point_probes", []),
      [zero7, north7]) lthy
  in next end
\<close>

lemma comma_source_point_checked_probes:
  "comma_source_point_trace (snd (snd ((Comma_Z,7,12)::comma_boundary_state)))
    (comma_finite_initial (Comma_Z,7,12)) 4 Comma_Terminal_Landmine"
  "comma_source_point_trace (snd (snd ((Comma_N,7,12)::comma_boundary_state)))
    (comma_finite_initial (Comma_N,7,12)) 1 (Comma_Terminal_Fork 2)"
  by (rule comma_source_point_probes)+

ML \<open>
  val checked = @{thms comma_source_point_checked_probes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Direct source point traces" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Direct source point traces"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
