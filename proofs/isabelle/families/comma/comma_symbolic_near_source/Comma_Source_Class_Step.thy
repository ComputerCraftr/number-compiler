theory Comma_Source_Class_Step
  imports Comma_Semantic_Phase_Program_Round
    Comma_Phase_Action_Source.Comma_Phase_Action_Source
    Comma_Decisive_Endpoint_Quotient.Comma_Decisive_Crossing_Shape
begin

definition comma_phase_program_continue_observer ::
    "nat \<Rightarrow> nat \<Rightarrow> comma_round_result \<Rightarrow> bool" where
  "comma_phase_program_continue_observer target phase output =
    (case output of
       Comma_Round_Cross (Comma_Entry f delta x) \<Rightarrow>
         comma_decade_root_admitted (Comma_Entry f delta x) \<and>
         (phase+delta) mod 924 = (phase+1) mod 924 \<and>
         comma_offset_orbit x=target
     | _ \<Rightarrow> False)"

definition comma_semantic_phase_program_continue_guard ::
    "nat \<Rightarrow> comma_semantic_port_program \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_semantic_phase_program_continue_guard phase program shift target =
    comma_semantic_phase_program_fold
      (comma_phase_program_continue_observer target) phase program shift"

lemma comma_semantic_phase_program_continue_guard_exact:
  "comma_semantic_phase_program_continue_guard phase program shift target =
    (comma_phase_classify_decade_control comma_offset_orbit
      (comma_decade_decode phase
        (comma_semantic_phase_program_round phase program shift)) =
      Comma_Phase_Class_Continue ((phase+1) mod 924) target)"
proof -
  have fused:
    "comma_semantic_phase_program_continue_guard phase program shift target =
      comma_phase_program_continue_observer target phase
        (comma_semantic_phase_program_round phase program shift)"
    unfolding comma_semantic_phase_program_continue_guard_def
    by (rule comma_semantic_phase_program_fold_observer_fusion)
  show ?thesis
    using fused
    by (cases "comma_semantic_phase_program_round phase program shift")
      (auto simp: comma_phase_program_continue_observer_def
        split: comma_finite_position.splits)
qed

definition comma_semantic_phase_program_for_class ::
    "nat \<Rightarrow> comma_semantic_port_program option" where
  "comma_semantic_phase_program_for_class cid =
    (if cid<46 then
       comma_entry_control_program 1 (comma_offset_representatives!cid)
     else None)"

definition comma_semantic_phase_program_class_step ::
    "nat \<Rightarrow> nat \<Rightarrow> nat comma_phase_class_action" where
  "comma_semantic_phase_program_class_step phase cid =
    (if phase<924 \<and> cid<46 then
       (case comma_semantic_phase_program_for_class cid of
          None \<Rightarrow> Comma_Phase_Class_Invalid
        | Some program \<Rightarrow>
            comma_phase_classify_decade_control comma_offset_orbit
              (comma_decade_decode phase
                (comma_semantic_phase_program_round phase program 0)))
     else Comma_Phase_Class_Invalid)"

lemma comma_direct_round_orbit_congruent:
  fixes left right phase :: nat
  assumes left: "left \<le> 90" and right: "right \<le> 90"
    and orbit: "comma_offset_orbit left = comma_offset_orbit right"
  shows "comma_decisive_endpoint_round phase (Comma_Entry 1 0 left) =
    comma_decisive_endpoint_round phase (Comma_Entry 1 0 right)"
proof -
  let ?l = "Comma_Entry 1 0 left"
  let ?r = "Comma_Entry 1 0 right"
  have admitted: "comma_round_admitted ?l" "comma_round_admitted ?r"
    using left right by simp_all
  have target: "comma_decisive_sector_target phase ?l = comma_decisive_sector_target phase ?r"
    using comma_decisive_sector_target_refines_fast[OF admitted(1), of phase]
      comma_decisive_sector_target_refines_fast[OF admitted(2), of phase]
      comma_sector_one_orbit_congruent[OF left right orbit, of phase] by simp
  have packets: "comma_decisive_endpoint_packet phase ?l = comma_decisive_endpoint_packet phase ?r"
    using target by (simp add: comma_decisive_endpoint_packet_def Let_def)
  obtain target event where packet: "comma_decisive_endpoint_packet phase ?l = (target,event)"
    by (cases "comma_decisive_endpoint_packet phase ?l") auto
  have right_packet: "comma_decisive_endpoint_packet phase ?r = (target,event)"
    using packet packets by simp
  show ?thesis
    using comma_decisive_endpoint_round_packet[OF admitted(1), of phase]
      comma_decisive_endpoint_round_packet[OF admitted(2), of phase]
      packet right_packet by (cases event) (auto split: if_splits)
qed

theorem comma_direct_program_source_action:
  fixes phase offset :: nat
  assumes phase: "phase < 924" and offset: "offset \<le> 90"
  shows "comma_semantic_phase_program_class_step phase (comma_offset_orbit offset) =
    comma_phase_classify_decade_control comma_offset_orbit
      (comma_decade_decode phase
        (comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset)))"
proof -
  let ?cid = "comma_offset_orbit offset"
  let ?rep = "comma_offset_representative offset"
  let ?source = "Comma_Entry 1 0 ?rep"
  have class_bound: "?cid < 46" by (rule comma_offset_orbit_bound)
  have rep_bound: "?rep \<le> 90" and rep_class: "comma_offset_orbit ?rep = ?cid"
    using comma_offset_representative_admitted[of offset] by blast+
  have entry_bound: "comma_sector_entry_bound 1 ?rep"
    using rep_bound by (simp add: comma_sector_entry_bound_def)
  have canonical: "comma_canonical_position_admitted ?source"
    using entry_bound by (simp add: comma_canonical_position_admitted_def)
  have admitted: "comma_round_admitted ?source"
    by (rule comma_canonical_position_implies_round_admitted[OF canonical])
  have normalized: "?source = comma_source_continuation_base ?source" by simp
  obtain core where program:
      "comma_entry_control_program 1 ?rep =
        Some (Comma_Entry_Core_Program 1 (?rep mod 10)
          (?rep mod comma_finite_period_fast 1 (?rep mod 10)) core)"
    using comma_entry_control_program_core[where f=1 and x="?rep"] by auto
  let ?program = "Comma_Entry_Core_Program 1 (?rep mod 10)
    (?rep mod comma_finite_period_fast 1 (?rep mod 10)) core"
  have binding: "comma_semantic_port_program_of_source ?source = Some ?program"
    using comma_semantic_port_program_of_entry[OF entry_bound] program by simp
  have program_round: "comma_semantic_phase_program_round phase ?program 0 =
      comma_decisive_endpoint_round phase ?source"
    using comma_semantic_phase_program_round_exact[OF canonical admitted normalized binding, of phase 0] by simp
  have same: "comma_offset_orbit ?rep = comma_offset_orbit offset" by (rule rep_class)
  have source_round: "comma_decisive_endpoint_round phase ?source =
      comma_decisive_endpoint_round phase (Comma_Entry 1 0 offset)"
    by (rule comma_direct_round_orbit_congruent[OF rep_bound offset same])
  have class_program: "comma_semantic_phase_program_class_step phase ?cid =
      comma_phase_classify_decade_control comma_offset_orbit
        (comma_decade_decode phase (comma_semantic_phase_program_round phase ?program 0))"
    using phase class_bound program
    by (simp add: comma_semantic_phase_program_class_step_def
      comma_semantic_phase_program_for_class_def comma_offset_representative_def)
  show ?thesis using class_program program_round source_round by simp
qed

lemma comma_source_class_step_continue_closed:
  fixes phase cid next_phase next_class :: nat
  assumes phase: "phase<924" and cid: "cid<46"
    and continued: "comma_semantic_phase_program_class_step phase cid =
      Comma_Phase_Class_Continue next_phase next_class"
  shows "next_phase=(phase+1) mod 924 \<and> next_class<46"
proof -
  let ?rep = "comma_offset_representatives!cid"
  have rep: "?rep \<le> 90" "comma_offset_orbit ?rep=cid"
    by (rule comma_orbit_representative_index[OF cid])+
  have action: "comma_semantic_phase_program_class_step phase cid =
    comma_phase_classify_decade_control comma_offset_orbit
      (comma_decade_decode phase
        (comma_decisive_endpoint_round phase (Comma_Entry 1 0 ?rep)))"
    using comma_direct_program_source_action[OF phase rep(1)] rep(2) by simp
  have admitted: "comma_round_admitted (Comma_Entry 1 0 ?rep)"
    using rep(1) by simp
  show ?thesis
  proof (cases "comma_decisive_endpoint_round phase (Comma_Entry 1 0 ?rep)")
    case (Comma_Round_Cross target)
    obtain x where shape: "x \<le> 90" "target=Comma_Entry 1 1 x"
      using comma_decisive_cross_shape[OF admitted Comma_Round_Cross] by auto
    have bound: "comma_offset_orbit x<46" by (rule comma_offset_orbit_bound)
    show ?thesis using action continued Comma_Round_Cross shape bound
      by (simp add: comma_decade_root_admitted_def)
  qed (use action continued in auto)
qed

lemma comma_semantic_phase_program_class_step_continue_closed:
  assumes valid: "comma_semantic_phase_class_valid phase cid"
    and continued:
      "comma_semantic_phase_program_class_step phase cid =
        Comma_Phase_Class_Continue next_phase next_class"
  shows "next_phase=(phase+1) mod 924"
    "comma_semantic_phase_class_valid next_phase next_class"
proof -
  have bounds: "phase<924" "cid<46"
    using valid by (auto simp: comma_semantic_phase_class_valid_def)
  have closure: "next_phase=(phase+1) mod 924 \<and> next_class<46"
    by (rule comma_source_class_step_continue_closed[OF bounds continued])
  show "next_phase=(phase+1) mod 924" using closure by simp
  show "comma_semantic_phase_class_valid next_phase next_class"
    using closure by (simp add: comma_semantic_phase_class_valid_def)
qed


ML \<open>
  val checked = @{thms comma_direct_round_orbit_congruent comma_direct_program_source_action
    comma_source_class_step_continue_closed};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Source class oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Source class skipped proof" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source class excludes legacy authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
