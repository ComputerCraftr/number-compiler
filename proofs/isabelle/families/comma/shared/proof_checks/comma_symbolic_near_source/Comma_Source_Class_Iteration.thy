theory Comma_Source_Class_Iteration
  imports Comma_Source_Class_Step
begin

definition comma_phase_class_continue_option_step ::
    "(nat \<Rightarrow> 'c \<Rightarrow> 'c comma_phase_class_action) \<Rightarrow>
     (nat \<times> 'c) option \<Rightarrow> (nat \<times> 'c) option"
where
  "comma_phase_class_continue_option_step step state =
    Option.bind state (\<lambda>(phase,cid).
      case step phase cid of
        Comma_Phase_Class_Continue next_phase next_cid \<Rightarrow>
          Some (next_phase,next_cid)
      | _ \<Rightarrow> None)"

definition comma_phase_class_continue_power ::
    "(nat \<Rightarrow> 'c \<Rightarrow> 'c comma_phase_class_action) \<Rightarrow>
     nat \<Rightarrow> (nat \<times> 'c) \<Rightarrow> (nat \<times> 'c) option"
where
  "comma_phase_class_continue_power step n state =
    (comma_phase_class_continue_option_step step ^^ n) (Some state)"

lemma comma_phase_class_continue_option_step_none [simp]:
  "comma_phase_class_continue_option_step step None = None"
  by (simp add: comma_phase_class_continue_option_step_def)

lemma comma_phase_class_continue_power_0 [simp]:
  "comma_phase_class_continue_power step 0 state = Some state"
  by (simp add: comma_phase_class_continue_power_def)

lemma comma_phase_class_continue_power_option:
  "(comma_phase_class_continue_option_step step ^^ n) initial =
    Option.bind initial (comma_phase_class_continue_power step n)"
proof (cases initial)
  case None
  have "(comma_phase_class_continue_option_step step ^^ n) None = None"
    by (induction n) simp_all
  then show ?thesis using None by simp
next
  case (Some state)
  then show ?thesis by (simp add: comma_phase_class_continue_power_def)
qed

lemma comma_phase_class_continue_power_Suc:
  "comma_phase_class_continue_power step (Suc n) state =
    Option.bind (comma_phase_class_continue_option_step step (Some state))
      (comma_phase_class_continue_power step n)"
proof -
  have "comma_phase_class_continue_power step (Suc n) state =
      (comma_phase_class_continue_option_step step ^^ n)
        (comma_phase_class_continue_option_step step (Some state))"
    by (simp only: comma_phase_class_continue_power_def
        funpow_Suc_right comp_apply)
  also have "... =
      Option.bind (comma_phase_class_continue_option_step step (Some state))
        (comma_phase_class_continue_power step n)"
    by (rule comma_phase_class_continue_power_option)
  finally show ?thesis .
qed

lemma comma_phase_class_continue_power_add:
  "comma_phase_class_continue_power step (m+n) state =
    Option.bind (comma_phase_class_continue_power step m state)
      (comma_phase_class_continue_power step n)"
proof -
  have "comma_phase_class_continue_power step (m+n) state =
      (comma_phase_class_continue_option_step step ^^ n)
        (comma_phase_class_continue_power step m state)"
    by (simp only: comma_phase_class_continue_power_def
        add.commute[of m n] funpow_add comp_apply)
  also have "... = Option.bind
      (comma_phase_class_continue_power step m state)
      (comma_phase_class_continue_power step n)"
    by (rule comma_phase_class_continue_power_option)
  finally show ?thesis .
qed

definition comma_program_continue_relation_qualitative ::
    "((nat \<times> nat) \<times> (nat \<times> nat)) set" where
  "comma_program_continue_relation_qualitative = {(child,parent).
    comma_semantic_phase_class_valid (fst parent) (snd parent) \<and>
    comma_semantic_phase_program_class_step (fst parent) (snd parent) =
      Comma_Phase_Class_Continue (fst child) (snd child)}"

ML_file "semantic_program_arithmetic.ML"

ML \<open>
  val checked = @{thms comma_phase_class_continue_option_step_none
    comma_phase_class_continue_power_0
    comma_phase_class_continue_power_option
    comma_phase_class_continue_power_Suc
    comma_phase_class_continue_power_add};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Oracle or skipped proof in Comma_Source_Class_Iteration";
\<close>

end
