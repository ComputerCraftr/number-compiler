theory Comma_Semantic_Phase_Program_Legacy_Output
  imports Comma_Symbolic_Near_Source.Comma_Semantic_Phase_Program_Source_Specialization
    Comma_Semantic_Phase_Class_Endpoint
begin

lemma comma_phase_program_action_at_source_round_output:
  assumes canonical: "comma_canonical_position_admitted source"
    and admitted: "comma_round_admitted source"
    and normalized: "source=comma_source_continuation_base source"
  shows "\<exists>action.
    comma_phase_program_action_at_source phase source = Some action \<and>
    comma_semantic_b1_source_slot_output phase action =
      comma_semantic_b1_round_output phase source"
proof -
  have action:
    "comma_phase_program_action_at_source phase source =
      Some (comma_semantic_b1_source_port_action source phase)"
    by (rule comma_phase_program_action_at_source_port_exact
      [OF canonical admitted normalized])
  have output_fact:
    "comma_semantic_b1_source_slot_output phase
        (comma_semantic_b1_source_port_action source phase) =
      comma_semantic_b1_round_output phase source"
    by (rule comma_semantic_b1_port_round_output[OF admitted normalized])
  show ?thesis using action output_fact by blast
qed

lemma comma_phase_program_action_at_source_selected_round_output:
  assumes canonical: "comma_canonical_position_admitted source"
    and admitted: "comma_round_admitted source"
    and normalized: "source=comma_source_continuation_base source"
    and selected: "comma_phase_program_action_at_source phase source = Some action"
  shows "comma_semantic_b1_source_slot_output phase action =
    comma_semantic_b1_round_output phase source"
proof -
  obtain chosen where chosen:
      "comma_phase_program_action_at_source phase source = Some chosen"
    and selected_output:
      "comma_semantic_b1_source_slot_output phase chosen =
        comma_semantic_b1_round_output phase source"
    using comma_phase_program_action_at_source_round_output
      [OF canonical admitted normalized] by blast
  have "chosen=action" using chosen selected by simp
  then show ?thesis using selected_output by simp
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Legacy phase-program output refinements"
    @{thms comma_phase_program_action_at_source_round_output
      comma_phase_program_action_at_source_selected_round_output};
\<close>

end
