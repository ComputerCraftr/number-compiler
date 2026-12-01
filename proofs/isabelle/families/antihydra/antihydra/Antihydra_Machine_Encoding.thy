theory Antihydra_Machine_Encoding
  imports Antihydra_Literal_TM
begin

text \<open>The compact code enumerates states A through F, each with its
blank then marked entry. Each defined entry writes 0 or 1, moves left or
right, and names the next state. Three dashes mean an undefined instruction,
which the literal semantics observes without moving or changing the tape.\<close>

fun ah_state_code :: "ah_state \<Rightarrow> string" where
  "ah_state_code StateA = ''A''"
| "ah_state_code StateB = ''B''"
| "ah_state_code StateC = ''C''"
| "ah_state_code StateD = ''D''"
| "ah_state_code StateE = ''E''"
| "ah_state_code StateF = ''F''"

definition ah_instruction_code :: "ah_instruction \<Rightarrow> string" where
  "ah_instruction_code t =
    (case t of (write, move, target) \<Rightarrow>
      case target of None \<Rightarrow> ''---''
      | Some state \<Rightarrow>
          (if write=Mark then ''1'' else ''0'') @
          (if move=1 then ''R'' else ''L'') @ ah_state_code state)"

definition ah_encoded_transition :: "ah_state \<Rightarrow> ah_symbol \<Rightarrow> string" where
  "ah_encoded_transition state symbol = ah_instruction_code (ah_transition state symbol)"

definition antihydra_compact_code :: string where
  "antihydra_compact_code =
    ah_encoded_transition StateA Blank @ ah_encoded_transition StateA Mark @ ''_'' @
    ah_encoded_transition StateB Blank @ ah_encoded_transition StateB Mark @ ''_'' @
    ah_encoded_transition StateC Blank @ ah_encoded_transition StateC Mark @ ''_'' @
    ah_encoded_transition StateD Blank @ ah_encoded_transition StateD Mark @ ''_'' @
    ah_encoded_transition StateE Blank @ ah_encoded_transition StateE Mark @ ''_'' @
    ah_encoded_transition StateF Blank @ ah_encoded_transition StateF Mark"

theorem antihydra_compact_code_exact:
  "antihydra_compact_code = ''1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA''"
  by (simp add: antihydra_compact_code_def ah_encoded_transition_def
      ah_instruction_code_def)

theorem antihydra_compact_all_ports:
  "map (\<lambda>(state, symbol). ah_encoded_transition state symbol)
    [(StateA, Blank), (StateA, Mark), (StateB, Blank), (StateB, Mark),
     (StateC, Blank), (StateC, Mark), (StateD, Blank), (StateD, Mark),
     (StateE, Blank), (StateE, Mark), (StateF, Blank), (StateF, Mark)] =
    [''1RB'', ''1RA'', ''0LC'', ''1LE'', ''1LD'', ''1LC'',
     ''1LA'', ''0LB'', ''1LF'', ''1RE'', ''---'', ''0RA'']"
  by (simp add: ah_encoded_transition_def ah_instruction_code_def)

text \<open>For this blank-start, binary machine the normal-form convention
fixes blank as 0, the first written nonblank symbol as 1, the first move
as right, and names the states by their first visits as A, B, C, D, E, F.
These visits all occur within the twelve physical startup moves.\<close>

definition ah_startup_controls :: "ah_state list" where
  "ah_startup_controls =
    [StateA, StateB, StateC, StateC, StateD, StateA, StateB,
     StateE, StateE, StateE, StateE, StateE, StateF]"

theorem antihydra_first_thirteen_controls:
  "map (\<lambda>n. ah_control ((ah_step ^^ n) ah_blank)) [0..<13] = ah_startup_controls"
proof -
  let ?c = "\<lambda>i. (ah_step ^^ i) ah_blank"
  have trace:
    "?c 0 = ah_blank" "?c 1 = ah_c1" "?c 2 = ah_c2" "?c 3 = ah_c3"
    "?c 4 = ah_c4" "?c 5 = ah_c5" "?c 6 = ah_c6" "?c 7 = ah_c7"
    "?c 8 = ah_c8" "?c 9 = ah_c9" "?c 10 = ah_c10" "?c 11 = ah_startup_section"
    by (simp_all only: numeral_nat funpow.simps comp_apply id_apply
        blank_startup_literal_steps)
  have twelve: "?c 12 = ah_step ah_startup_section"
    by (simp only: numeral_nat funpow.simps comp_apply id_apply
        blank_startup_literal_steps)
  have last: "ah_control (?c 12) = StateF"
    unfolding twelve
    by (simp add: ah_startup_section_def ah_step_def ah_read_def ah_write_def)
  have upto: "[0..<13] = [0,1,2,3,4,5,6,7,8,9,10,11,12::nat]"
    by (simp add: numeral_nat upt_rec)
  show ?thesis
    unfolding upto ah_startup_controls_def
    apply (simp only: list.map trace last)
    by (simp add: ah_blank_def ah_c1_def ah_c2_def ah_c3_def ah_c4_def ah_c5_def
      ah_c6_def ah_c7_def ah_c8_def ah_c9_def ah_c10_def ah_startup_section_def)
qed

definition ah_first_visit_order :: "ah_state list \<Rightarrow> ah_state list" where
  "ah_first_visit_order states = remdups (rev states)"

text \<open>Reversing before and after duplicate removal retains first,
rather than last, occurrences.\<close>
definition ah_first_visits :: "ah_state list \<Rightarrow> ah_state list" where
  "ah_first_visits states = rev (ah_first_visit_order states)"

definition ah_binary_first_visit_tnf :: bool where
  "ah_binary_first_visit_tnf \<longleftrightarrow>
     ah_control ah_blank = StateA \<and> ah_read ah_blank = Blank \<and>
     ah_transition StateA Blank = (Mark, 1, Some StateB) \<and>
     map (\<lambda>n. ah_control ((ah_step ^^ n) ah_blank)) [0..<13] =
       ah_startup_controls \<and>
     ah_first_visits ah_startup_controls =
       [StateA, StateB, StateC, StateD, StateE, StateF] \<and>
     ah_transition StateF Blank = (Blank, 0, None)"

theorem antihydra_first_visit_tnf:
  "ah_binary_first_visit_tnf"
  unfolding ah_binary_first_visit_tnf_def
  apply (simp only: antihydra_first_thirteen_controls)
  by (simp add: ah_first_visits_def ah_first_visit_order_def
      ah_startup_controls_def ah_blank_def ah_read_def)

theorem antihydra_tnf_labels_and_orientation_unique:
  fixes rename :: "ah_state \<Rightarrow> ah_state" and orientation :: int
  assumes injective: "inj rename"
    and labels:
    "ah_first_visits (map rename ah_startup_controls) =
       [StateA, StateB, StateC, StateD, StateE, StateF]"
    and orientation: "orientation \<in> {-1,1}" "orientation * 1 = 1"
  shows "rename = id" "orientation = 1"
proof -
  have ordered: "[rename StateA, rename StateB, rename StateC, rename StateD,
                  rename StateE, rename StateF] =
                 [StateA, StateB, StateC, StateD, StateE, StateF]"
    using labels
    by (simp add: ah_first_visits_def ah_first_visit_order_def ah_startup_controls_def
        remdups_append inj_eq[OF injective])
  then have fixed: "rename StateA = StateA" "rename StateB = StateB"
    "rename StateC = StateC" "rename StateD = StateD"
    "rename StateE = StateE" "rename StateF = StateF" by auto
  show "rename = id"
  proof (rule ext)
    fix state
    show "rename state = id state" by (cases state; simp add: fixed)
  qed
  show "orientation = 1" using orientation by simp
qed

theorem antihydra_blank_and_halt_contract:
  "ah_control ah_blank = StateA" "ah_read ah_blank = Blank"
  "ah_transition StateF Blank = (Blank, 0, None)"
  "\<lbrakk>ah_control c = StateF; ah_read c = Blank; \<not> ah_halted c\<rbrakk>
     \<Longrightarrow> ah_head (ah_step c) = ah_head c \<and>
       ah_ones (ah_step c) = ah_ones c \<and>
       ah_left (ah_step c) = ah_left c \<and>
       ah_right (ah_step c) = ah_right c \<and> ah_halted (ah_step c)"
  by (simp_all add: ah_blank_def ah_read_def halt_boundary_does_not_move_or_write)

ML \<open>
  val checked = @{thms antihydra_compact_code_exact antihydra_compact_all_ports
    antihydra_first_thirteen_controls antihydra_first_visit_tnf
    antihydra_tnf_labels_and_orientation_unique antihydra_blank_and_halt_contract};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Antihydra encoding or normal form depends on an untrusted proof";
\<close>

end
