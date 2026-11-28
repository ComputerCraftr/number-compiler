theory Comma_Phase134_Qualitative_Stop
  imports Comma_Qualitative_Stop
    Comma_Symbolic_Near_Source.Comma_Source_Phase134_Termination
begin

text \<open>Composition of the checked single-phase barrier and the generic
well-founded physical Stop consumer. The only Continue relation is the one
owned by the imported generic theory. This does not establish the B32 cap.\<close>

theorem comma_phase134_wf_physical_typed_stop:
  fixes phase offset :: nat
  assumes source: "comma_decade_admitted (Comma_Decade phase offset)"
  shows "\<exists>h terminal. comma_decade_exact_summary (Comma_Decade phase offset) h terminal"
  by (rule comma_qualitative_wf_source_typed_stop
      [OF comma_continue_phase_134_qualitative_wf source])

text \<open>The legacy B32 application is separately guarded: the existing
comma_semantic_b1_action_stop_from_exact_summary theorem requires height \<le> 26.
Neither the qualitative wf result nor the typed existential above supplies it.\<close>



ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Phase-134 qualitative typed Stop composition"
    ["comma_continue_qualitative_source_typed_stop", "comma_single_source_summary_if_not_survives_draft",
     "comma_frontier_m204_bellman_native", "comma_program_absent_power_draft",
     "comma_program_single_phase_continue_wf_draft"]
    @{thms comma_continue_phase_134_qualitative_wf comma_phase134_wf_physical_typed_stop};
\<close>

end
