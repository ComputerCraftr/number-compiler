theory Comma_Source_Class_Guards
  imports Comma_Source_Round_Guards
begin

unbundle bit_operations_syntax

text \<open>One source-issued decade action retains the selected continuation
class or the exact typed terminal. The physical phase is bound separately by
the receiving guard. Invalid remains explicit and cannot be treated as Stop.\<close>

datatype comma_guarded_decade =
    Comma_Guarded_Live nat
  | Comma_Guarded_Stop nat comma_decade_terminal
  | Comma_Guarded_Invalid

fun comma_guard_class_result :: "nat comma_phase_class_action \<Rightarrow> comma_guarded_decade" where
  "comma_guard_class_result (Comma_Phase_Class_Continue phase cid) = Comma_Guarded_Live cid"
| "comma_guard_class_result (Comma_Phase_Class_Fork a delta) =
    (if delta=0 then Comma_Guarded_Stop 0 (Comma_Terminal_Fork a) else Comma_Guarded_Invalid)"
| "comma_guard_class_result (Comma_Phase_Class_Landmine delta) =
    (if delta=0 then Comma_Guarded_Stop 0 Comma_Terminal_Landmine else Comma_Guarded_Invalid)"
| "comma_guard_class_result Comma_Phase_Class_Invalid = Comma_Guarded_Invalid"

definition comma_guard_round_result :: "comma_round_result \<Rightarrow> comma_guarded_decade" where
  "comma_guard_round_result =
    comma_guard_class_result \<circ> comma_phase_classify_decade_control comma_offset_orbit
      \<circ> comma_decade_decode 0"

lemma comma_guard_round_result_phase:
  "comma_guard_round_result out = comma_guard_class_result
    (comma_phase_classify_decade_control comma_offset_orbit (comma_decade_decode phase out))"
proof (cases out)
  case (Comma_Round_Cross position)
  then show ?thesis
    by (cases position) (auto simp: comma_guard_round_result_def split: if_splits)
qed (simp_all add: comma_guard_round_result_def)

definition comma_guarded_decade_atom :: "nat \<Rightarrow> (nat \<times> comma_guarded_decade) list" where
  "comma_guarded_decade_atom cid =
    (case comma_semantic_phase_program_for_class cid of
      None \<Rightarrow> [(mask 924,Comma_Guarded_Invalid)]
    | Some program \<Rightarrow>
        map (\<lambda>(guard,out). (guard,comma_guard_round_result out))
          (comma_guarded_round_rows program 0 (mask 924)))"

lemma comma_guarded_decade_atom_point:
  assumes phase: "phase < 924" and cid: "cid < 46"
  shows "(\<exists>g. (g,result) \<in> set (comma_guarded_decade_atom cid) \<and> bit g phase) =
    (result = comma_guard_class_result (comma_semantic_phase_program_class_step phase cid))"
proof (cases "comma_semantic_phase_program_for_class cid")
  case None
  then show ?thesis using phase cid
    by (simp add: comma_guarded_decade_atom_def comma_semantic_phase_program_class_step_def
      bit_mask_iff)
next
  case (Some program)
  have raw: "(\<exists>g. (g,out) \<in> set (comma_guarded_round_rows program 0 (mask 924))
      \<and> bit g phase) = (out = comma_semantic_phase_program_round phase program 0)" for out
    using comma_guarded_round_rows_point[OF phase, of out program 0 "mask 924"] phase
    by (simp add: bit_mask_iff)
  have "(\<exists>g. (g,result) \<in> set (comma_guarded_decade_atom cid) \<and> bit g phase) =
      (result = comma_guard_round_result (comma_semantic_phase_program_round phase program 0))"
  proof
    assume "\<exists>g. (g,result) \<in> set (comma_guarded_decade_atom cid) \<and> bit g phase"
    then obtain g out where member: "(g,out) \<in> set (comma_guarded_round_rows program 0 (mask 924))"
      and active: "bit g phase" and result: "result = comma_guard_round_result out"
      by (auto simp: comma_guarded_decade_atom_def Some)
    have "out = comma_semantic_phase_program_round phase program 0"
      using raw[of out] member active by blast
    with result show "result = comma_guard_round_result (comma_semantic_phase_program_round phase program 0)"
      by simp
  next
    assume result: "result = comma_guard_round_result (comma_semantic_phase_program_round phase program 0)"
    obtain g where member: "(g,comma_semantic_phase_program_round phase program 0)
        \<in> set (comma_guarded_round_rows program 0 (mask 924))" and active: "bit g phase"
      using raw[of "comma_semantic_phase_program_round phase program 0"] by blast
    show "\<exists>g. (g,result) \<in> set (comma_guarded_decade_atom cid) \<and> bit g phase"
      using member active result by (auto simp: comma_guarded_decade_atom_def Some)
  qed
  moreover have phase_eq: "comma_guard_round_result (comma_semantic_phase_program_round phase program 0) =
      comma_guard_class_result (comma_phase_classify_decade_control comma_offset_orbit
        (comma_decade_decode phase (comma_semantic_phase_program_round phase program 0)))"
    by (rule comma_guard_round_result_phase)
  ultimately show ?thesis using Some phase cid
    by (simp add: comma_semantic_phase_program_class_step_def phase_eq)
qed

ML \<open>
  val checked = @{thms comma_guard_round_result_phase comma_guarded_decade_atom_point};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "unexpected oracle in source class guards";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "skipped source class guards" else ();
\<close>
end
