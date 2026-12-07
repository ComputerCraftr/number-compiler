theory Comma_Phase_Action_Source
  imports Comma_Decade_Residual_Core.Comma_Decade_Residual_Core
    Comma_Entry_Arithmetic.Comma_Entry_Arithmetic
begin

definition comma_semantic_phase_class_valid :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_semantic_phase_class_valid phase class \<longleftrightarrow>
    phase<924 \<and> class<46"

datatype 'c comma_phase_class_action =
    Comma_Phase_Class_Invalid
  | Comma_Phase_Class_Fork nat nat
  | Comma_Phase_Class_Landmine nat
  | Comma_Phase_Class_Continue nat 'c

fun comma_phase_classify_decade_control ::
    "(nat \<Rightarrow> 'c) \<Rightarrow> comma_decade_outcome \<Rightarrow>
      'c comma_phase_class_action"
where
  "comma_phase_classify_decade_control class_of (Comma_Decade_Fork a d) =
    Comma_Phase_Class_Fork a d"
| "comma_phase_classify_decade_control class_of (Comma_Decade_Landmine d) =
    Comma_Phase_Class_Landmine d"
| "comma_phase_classify_decade_control class_of
      (Comma_Decade_Continue (Comma_Decade phase x)) =
    Comma_Phase_Class_Continue phase (class_of x)"
| "comma_phase_classify_decade_control class_of Comma_Decade_Invalid =
    Comma_Phase_Class_Invalid"

lemma comma_phase_classify_invalid_iff:
  "comma_phase_classify_decade_control class_of outcome =
      Comma_Phase_Class_Invalid \<longleftrightarrow>
    outcome = Comma_Decade_Invalid"
proof (cases outcome)
  case (Comma_Decade_Continue target)
  then show ?thesis by (cases target) simp
qed simp_all

lemma comma_phase_classify_continue_iff:
  "comma_phase_classify_decade_control class_of outcome =
      Comma_Phase_Class_Continue next_phase next_class \<longleftrightarrow>
    (\<exists>next_offset. outcome =
      Comma_Decade_Continue (Comma_Decade next_phase next_offset) \<and>
      next_class = class_of next_offset)"
proof (cases outcome)
  case (Comma_Decade_Continue target)
  then show ?thesis by (cases target) auto
qed auto

ML \<open>
  val checked = @{thms comma_phase_classify_invalid_iff comma_phase_classify_continue_iff};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Phase action source oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Phase action source skipped proof" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Phase action source excludes legacy authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
