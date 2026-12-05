theory Comma_Compiled_Round_Contract
  imports Comma_Descriptor_Program_Fold.Comma_Descriptor_Program_Fold
begin

definition comma_compiled_round_checked ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_round_descriptor \<Rightarrow>
    (comma_finite_position \<times> comma_finite_sector_program) list \<Rightarrow> bool" where
  "comma_compiled_round_checked phase source descriptor programs \<longleftrightarrow>
    phase < 924 \<and> comma_round_admitted source \<and>
    descriptor = comma_source_round_descriptor phase source \<and>
    list_all (\<lambda>key. case map_of programs key of
      None \<Rightarrow> False | Some program \<Rightarrow> comma_sector_program_checked phase key program)
      (comma_program_descriptor_sources descriptor)"

theorem comma_compiled_round_exact:
  assumes checked: "comma_compiled_round_checked phase source descriptor programs"
    and exponent: "5 \<le> p" and phase: "p mod 924 = phase"
  defines "lookup \<equiv> \<lambda>key. the (map_of programs key)"
  shows "comma_programmed_descriptor_duration p lookup descriptor = fst (comma_symbolic_round_receipt p source)"
    "j \<le> comma_programmed_descriptor_duration p lookup descriptor \<Longrightarrow>
      comma_programmed_descriptor_point p lookup descriptor j = comma_symbolic_round_point p source j"
proof -
  have admitted: "comma_round_admitted source" and bounded: "phase < 924"
    and descriptor: "descriptor = comma_source_round_descriptor phase source"
    and valid: "list_all (\<lambda>key. case map_of programs key of None \<Rightarrow> False
      | Some program \<Rightarrow> comma_sector_program_checked phase key program)
      (comma_program_descriptor_sources descriptor)"
    using checked by (auto simp: comma_compiled_round_checked_def)
  have source_programs: "list_all (\<lambda>key. comma_sector_program_checked phase key (lookup key))
      (comma_program_descriptor_sources descriptor)"
    using valid by (auto simp: lookup_def list_all_iff split: option.splits)
  have same: "comma_source_round_descriptor phase source = comma_source_round_descriptor p source"
    by (rule comma_source_round_descriptor_phase_congruent) (use bounded phase in simp)
  note fold = comma_descriptor_program_fold_exact[OF source_programs exponent phase]
  note native = comma_source_round_descriptor_exact[OF admitted, of p]
  show "comma_programmed_descriptor_duration p lookup descriptor = fst (comma_symbolic_round_receipt p source)"
    using fold(1) native descriptor same by simp
  assume cut: "j \<le> comma_programmed_descriptor_duration p lookup descriptor"
  show "comma_programmed_descriptor_point p lookup descriptor j = comma_symbolic_round_point p source j"
    using fold(2)[OF cut] native descriptor same by simp
qed

text \<open>A cached descriptor is reusable across phase origins only when
every chart program along its ordered path remains checked at the receiving
phase. This is stronger than matching the root Entry residue: later Entry
charts carry their own local periods and selector residues. The descriptor
and program table remain the ordered action; the absolute exponent is still
interpreted by the existing exact fold and is not part of the reusable
program payload.\<close>

lemma comma_program_descriptor_sources_contains_root:
  "source \<in> set (comma_program_descriptor_sources
    (comma_source_round_descriptor phase source))"
  by (subst comma_source_round_descriptor.simps)
    (auto simp: Let_def split: prod.splits comma_finite_move.splits if_splits)

lemma comma_decisive_endpoint_packet_rebase_checked:
  assumes phase_bound: "phase < 924" and phase'_bound: "phase' < 924"
    and old_checked: "comma_sector_program_checked phase source program"
    and new_checked: "comma_sector_program_checked phase' source program"
  shows "comma_decisive_endpoint_packet phase source =
    comma_decisive_endpoint_packet phase' source"
proof (cases source)
  case (Comma_Entry f delta offset)
  obtain h period width germ entry near where program:
    "program = Comma_Entry_Program h period width germ entry near"
    and old_entry:
      "comma_entry_program_checked phase f delta offset h period width germ entry near"
    and new_entry:
      "comma_entry_program_checked phase' f delta offset h period width germ entry near"
    using old_checked new_checked Comma_Entry
    by (cases program)
      (auto simp: comma_sector_program_checked.simps)
  have headroom:
    "comma_finite_headroom f phase delta offset =
      comma_finite_headroom f phase' delta offset"
    using old_entry new_entry by (auto simp: comma_entry_program_checked_def)
  have sector: "1 \<le> f" "f \<le> 9"
    using old_entry by (auto simp: comma_entry_program_checked_def)
  have fast_target:
    "comma_fast_sector_target phase (Comma_Entry f delta offset) =
      comma_fast_sector_target phase' (Comma_Entry f delta offset)"
    using headroom phase_bound phase'_bound sector
    by (simp add: comma_fast_sector_target.simps comma_fast_step.simps
      comma_finite_headroom_fast_correct)
  have admitted: "comma_round_admitted (Comma_Entry f delta offset)"
    using old_entry by (auto simp: comma_entry_program_checked_def comma_round_admitted.simps)
  have target:
    "comma_decisive_sector_target phase (Comma_Entry f delta offset) =
      comma_decisive_sector_target phase' (Comma_Entry f delta offset)"
    using fast_target comma_decisive_sector_target_refines_fast[OF admitted, of phase]
      comma_decisive_sector_target_refines_fast[OF admitted, of phase'] by simp
  obtain next_f next_delta next_headroom where near:
    "comma_decisive_sector_target phase (Comma_Entry f delta offset) =
      Comma_Near next_f next_delta next_headroom"
    by (rule comma_decisive_sector_target_near[OF admitted])
  have event:
    "comma_fast_step (phase mod 924)
        (comma_decisive_sector_target phase (Comma_Entry f delta offset)) =
      comma_fast_step (phase' mod 924)
        (comma_decisive_sector_target phase' (Comma_Entry f delta offset))"
    using target near phase_bound phase'_bound by (simp add: comma_fast_step.simps)
  show ?thesis
    using target event Comma_Entry
    by (simp add: comma_decisive_endpoint_packet_def Let_def)
next
  case (Comma_Near f delta headroom)
  obtain germ near where program:
    "program = Comma_Near_Program germ near"
    and old_near: "comma_near_program_checked f headroom germ near"
    using old_checked Comma_Near
    by (cases program) (auto simp: comma_sector_program_checked.simps)
  have admitted: "comma_round_admitted (Comma_Near f delta headroom)"
    using old_near by (auto simp: comma_near_program_checked_def comma_round_admitted.simps)
  show ?thesis
    using Comma_Near phase_bound phase'_bound
    by (simp add: comma_decisive_endpoint_packet_def Let_def
      comma_decisive_sector_target_refines_fast[OF admitted])
qed

lemma comma_source_round_descriptor_packet_rebase:
  assumes admitted: "comma_round_admitted source"
    and packets:
      "\<forall>key\<in>set (comma_program_descriptor_sources
        (comma_source_round_descriptor phase source)).
        comma_decisive_endpoint_packet (phase mod 924) key =
          comma_decisive_endpoint_packet (phase' mod 924) key"
  shows "comma_source_round_descriptor phase source =
    comma_source_round_descriptor phase' source"
  using admitted packets
proof (induction phase source arbitrary: phase' rule:
    comma_source_round_descriptor.induct[case_names step])
  case (step phase source)
  have root_in:
    "source \<in> set (comma_program_descriptor_sources
      (comma_source_round_descriptor phase source))"
    by (rule comma_program_descriptor_sources_contains_root)
  have root_packet:
    "comma_decisive_endpoint_packet (phase mod 924) source =
      comma_decisive_endpoint_packet (phase' mod 924) source"
    using step.prems(2) root_in by blast
  obtain target event where packet:
    "comma_decisive_endpoint_packet (phase mod 924) source = (target,event)"
    by (cases "comma_decisive_endpoint_packet (phase mod 924) source") auto
  have packet':
    "comma_decisive_endpoint_packet (phase' mod 924) source = (target,event)"
    using root_packet packet by simp
  have unfold:
    "comma_source_round_descriptor phase source =
      (case event of Comma_Next successor \<Rightarrow>
        if comma_round_crossing target successor
        then Comma_Descriptor_Cross source successor
        else Comma_Descriptor_Next source successor
          (comma_source_round_descriptor phase successor)
       | _ \<Rightarrow> Comma_Descriptor_Stop source)"
    using step.prems(1) packet
    by (subst comma_source_round_descriptor.simps)
      (simp add: Let_def)
  have unfold':
    "comma_source_round_descriptor phase' source =
      (case event of Comma_Next successor \<Rightarrow>
        if comma_round_crossing target successor
        then Comma_Descriptor_Cross source successor
        else Comma_Descriptor_Next source successor
          (comma_source_round_descriptor phase' successor)
       | _ \<Rightarrow> Comma_Descriptor_Stop source)"
    using step.prems(1) packet'
    by (subst comma_source_round_descriptor.simps)
      (simp add: Let_def)
  show ?case
  proof (cases event)
    case (Comma_Next successor)
    have next_admitted: "comma_round_admitted successor"
    proof -
      have target_admitted: "comma_round_admitted target"
        using comma_decisive_packet_target_admitted[OF step.prems(1), of "phase mod 924"] packet
        by simp
      have finite: "comma_finite_step (phase mod 924) target = Comma_Next successor"
        using packet Comma_Next
        by (auto simp: comma_decisive_endpoint_packet_def Let_def comma_fast_step_correct)
      show ?thesis by (rule comma_round_next_admitted[OF target_admitted finite])
    qed
    show ?thesis
    proof (cases "comma_round_crossing target successor")
      case True
      then show ?thesis using unfold unfold' Comma_Next by simp
    next
      case False
      have tail_packets:
        "\<forall>key\<in>set (comma_program_descriptor_sources
            (comma_source_round_descriptor phase successor)).
          comma_decisive_endpoint_packet (phase mod 924) key =
            comma_decisive_endpoint_packet (phase' mod 924) key"
      proof (intro ballI)
        fix key
        assume key_in:
          "key \<in> set (comma_program_descriptor_sources
            (comma_source_round_descriptor phase successor))"
        have key_full:
          "key \<in> set (comma_program_descriptor_sources
            (comma_source_round_descriptor phase source))"
          using key_in False Comma_Next unfold by simp
        show "comma_decisive_endpoint_packet (phase mod 924) key =
            comma_decisive_endpoint_packet (phase' mod 924) key"
          using step.prems(2) key_full by blast
      qed
      have tail:
        "comma_source_round_descriptor phase successor =
          comma_source_round_descriptor phase' successor"
        by (rule step.IH[OF step.prems(1) packet[symmetric] refl Comma_Next
              False next_admitted tail_packets])
      show ?thesis using unfold unfold' Comma_Next False tail by simp
    qed
  qed (use unfold unfold' in simp_all)
qed

theorem comma_compiled_round_rebase:
  assumes checked: "comma_compiled_round_checked phase source descriptor programs"
    and new_phase: "phase' < 924"
    and rechecked:
      "list_all (\<lambda>key. case map_of programs key of
        None \<Rightarrow> False | Some program \<Rightarrow>
          comma_sector_program_checked phase' key program)
        (comma_program_descriptor_sources descriptor)"
  shows "comma_compiled_round_checked phase' source descriptor programs"
proof -
  have admitted: "comma_round_admitted source"
    and old_phase: "phase < 924"
    and descriptor: "descriptor = comma_source_round_descriptor phase source"
    and old_checked:
      "list_all (\<lambda>key. case map_of programs key of
        None \<Rightarrow> False | Some program \<Rightarrow>
          comma_sector_program_checked phase key program)
        (comma_program_descriptor_sources descriptor)"
    using checked by (auto simp: comma_compiled_round_checked_def)
  have packet_rebase:
    "\<forall>key\<in>set (comma_program_descriptor_sources
        (comma_source_round_descriptor phase source)).
        comma_decisive_endpoint_packet (phase mod 924) key =
          comma_decisive_endpoint_packet (phase' mod 924) key"
  proof (intro ballI)
    fix key
    assume key_in:
      "key \<in> set (comma_program_descriptor_sources
        (comma_source_round_descriptor phase source))"
    have key_desc: "key \<in> set (comma_program_descriptor_sources descriptor)"
      using key_in descriptor by simp
    obtain old_program new_program where old_lookup:
      "map_of programs key = Some old_program"
      and new_lookup: "map_of programs key = Some new_program"
      using old_checked rechecked key_desc
      by (auto simp: list_all_iff split: option.splits)
    have same_program: "old_program = new_program"
      using old_lookup new_lookup by simp
    have old_fact: "comma_sector_program_checked phase key old_program"
      and new_fact: "comma_sector_program_checked phase' key new_program"
      using old_checked rechecked key_desc old_lookup new_lookup
      by (auto simp: list_all_iff split: option.splits)
    show "comma_decisive_endpoint_packet (phase mod 924) key =
        comma_decisive_endpoint_packet (phase' mod 924) key"
      using comma_decisive_endpoint_packet_rebase_checked[OF old_phase new_phase
        old_fact] new_fact same_program old_phase new_phase by simp
  qed
  have descriptor_rebase:
    "comma_source_round_descriptor phase source =
      comma_source_round_descriptor phase' source"
    by (rule comma_source_round_descriptor_packet_rebase[OF admitted packet_rebase])
  show ?thesis
    using checked new_phase rechecked descriptor_rebase
    by (auto simp: comma_compiled_round_checked_def)
qed


type_synonym comma_compiled_round =
  "comma_round_descriptor \<times> (comma_finite_position \<times> comma_finite_sector_program) list"

definition comma_compiled_point_checked ::
  "(nat \<times> comma_finite_position) list \<Rightarrow> comma_compiled_round list \<Rightarrow> bool" where
  "comma_compiled_point_checked requests programs \<longleftrightarrow>
    list_all2 (\<lambda>(phase,source) (descriptor,table).
      comma_compiled_round_checked phase source descriptor table) requests programs"

lemma comma_compiled_point_nil: "comma_compiled_point_checked [] []"
  by (simp add: comma_compiled_point_checked_def)

lemma comma_compiled_point_cons:
  assumes "comma_compiled_round_checked phase source descriptor table"
    and "comma_compiled_point_checked requests programs"
  shows "comma_compiled_point_checked ((phase,source)#requests) ((descriptor,table)#programs)"
  using assms by (simp add: comma_compiled_point_checked_def)

lemma comma_compiled_points_nil: "list_all2 comma_compiled_point_checked [] []"
  by simp

lemma comma_compiled_points_cons:
  assumes "comma_compiled_point_checked request programs"
    and "list_all2 comma_compiled_point_checked requests rest"
  shows "list_all2 comma_compiled_point_checked (request#requests) (programs#rest)"
  using assms by simp

ML \<open>
  val checked = @{thms comma_compiled_round_exact comma_decisive_endpoint_packet_rebase_checked
    comma_source_round_descriptor_packet_rebase comma_compiled_round_rebase
    comma_compiled_point_nil comma_compiled_point_cons
    comma_compiled_points_nil comma_compiled_points_cons};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled round exact cut contract"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
