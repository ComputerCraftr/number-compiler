theory Comma_Symbolic_Source_Cycle_Witness
  imports Comma_Symbolic_Source_Cycle_Physical.Comma_Symbolic_Source_Cycle_Physical
    Comma_Symbolic_Source_Live_Cycle_Assembly.Comma_Symbolic_Source_Live_Cycle_Assembly
begin

theorem comma_source20_north_source_live:
  "comma_literal_unbounded 19999999999"
  by (rule comma_source20_live_from_checked_cycle[OF comma_source_live_cycle_checked])

ML \<open>
  val checked = @{thms comma_source20_north_source_live};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Concrete source20 north live cycle"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
