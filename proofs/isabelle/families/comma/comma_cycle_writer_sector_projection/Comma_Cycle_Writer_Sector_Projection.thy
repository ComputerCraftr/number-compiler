theory Comma_Cycle_Writer_Sector_Projection
  imports Comma_Cycle_Writer_Requests.Comma_Cycle_Writer_Requests
    Comma_Source_Sector_Formula.Comma_Source_Sector_Formula
begin

text \<open>A sector request is identified solely by its normalized phase and
chart position. Absolute exponent and literal cut are query inputs, never
part of the finite request key.\<close>

definition comma_writer_sector_request_valid :: "nat \<times> comma_finite_position \<Rightarrow> bool" where
  "comma_writer_sector_request_valid request \<longleftrightarrow>
    (case request of (phase,source) \<Rightarrow> phase < 924 \<and> comma_round_admitted source)"


lemma comma_descriptor_sector_requests_admitted:
  assumes "comma_round_admitted source"
  shows "list_all comma_round_admitted (comma_descriptor_sector_requests (comma_source_round_descriptor p source))"
  using assms
proof (induction p source rule: comma_source_round_descriptor.induct[case_names step])
  case (step p source)
  obtain target event where packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,event)"
    by (cases "comma_decisive_endpoint_packet (p mod 924) source") auto
  show ?case
  proof (cases event)
    case (Comma_Next successor)
    have target: "comma_round_admitted target"
      using comma_decisive_packet_target_admitted[OF step.prems, of "p mod 924"] packet by simp
    have finite: "comma_finite_step (p mod 924) target = Comma_Next successor"
      using packet Comma_Next by (auto simp: comma_decisive_endpoint_packet_def Let_def comma_fast_step_correct)
    have next_admitted: "comma_round_admitted successor"
      by (rule comma_round_next_admitted[OF target finite])
    show ?thesis using step packet Comma_Next next_admitted
      by (subst comma_source_round_descriptor.simps) (auto simp: Let_def split: if_splits)
  qed (use step.prems packet in \<open>subst comma_source_round_descriptor.simps; auto simp: Let_def\<close>)+
qed

lemma comma_point_sector_requests_valid:
  assumes "phase < 924" "comma_round_admitted source"
  shows "list_all comma_writer_sector_request_valid (comma_point_sector_requests (phase,source))"
  using comma_descriptor_sector_requests_admitted[OF assms(2), of "phase+924"] assms(1)
  by (simp add: comma_point_sector_requests_def comma_writer_sector_request_valid_def list_all_iff)

lemma comma_writer_sector_request_exact_cut:
  assumes valid: "comma_writer_sector_request_valid (phase,source)"
    and exponent: "5 \<le> p" and phase: "p mod 924 = phase"
    and cut: "j \<le> comma_descriptor_sector_elapsed p source"
  shows "comma_literal_path j (comma_chart_value p source) (comma_descriptor_sector_cut p source j) \<and>
    comma_literal_path (comma_descriptor_sector_elapsed p source-j)
      (comma_descriptor_sector_cut p source j)
      (comma_chart_value p (comma_decisive_sector_target phase source))"
proof -
  have admitted: "comma_round_admitted source" using valid by (simp add: comma_writer_sector_request_valid_def)
  have native: "j \<le> comma_symbolic_sector_duration p source"
    using cut by (simp only: comma_descriptor_sector_formulas_exact)
  show ?thesis
    using comma_symbolic_sector_cut_exact[OF admitted exponent native] phase
    by (simp only: comma_descriptor_sector_formulas_exact)
qed

lemma comma_writer_sector_request_phase_key:
  assumes "phase < 924" "p mod 924 = phase"
  shows "comma_point_sector_requests (phase,source) =
    map (Pair phase) (comma_descriptor_sector_requests (comma_source_round_descriptor p source))"
  by (rule comma_point_sector_requests_phase_transport[OF assms])

ML \<open>
  val checked = @{thms comma_descriptor_sector_requests_admitted comma_point_sector_requests_valid
    comma_writer_sector_request_exact_cut comma_writer_sector_request_phase_key};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Cycle writer sector projection"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
