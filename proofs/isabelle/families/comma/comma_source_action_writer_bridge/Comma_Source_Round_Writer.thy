theory Comma_Source_Round_Writer
  imports Comma_Source_Action_Writer_Bridge
    Comma_Symbolic_Writer_Algebra.Comma_Symbolic_Weighted_Power
    Comma_Decisive_Endpoint_Quotient.Comma_Source_Continuation_DAG
begin

text \<open>A round that crosses the decade leaves an active chart position.
A crossing rebases its actual chart shift into the exponent; a terminal
round records its actual typed outcome and makes subsequent applications
zero-duration. That lets dyadic writer composition retain the
first terminal and its chronological physical prefix.\<close>

type_synonym comma_source_writer_state =
  "nat \<times> comma_finite_position \<times> comma_round_result option"

definition comma_source_writer_value :: "comma_source_writer_state \<Rightarrow> nat" where
  "comma_source_writer_value state = (case state of (p,source,_) \<Rightarrow>
    comma_chart_value p source)"

definition comma_source_writer_admitted :: "comma_source_writer_state \<Rightarrow> bool" where
  "comma_source_writer_admitted state = (case state of (p,source,_) \<Rightarrow>
    5 \<le> p \<and> comma_round_admitted source)"

definition comma_source_round_writer :: "comma_source_writer_state comma_symbolic_writer_action" where
  "comma_source_round_writer =
    \<lparr>comma_writer_advance = (\<lambda>(p,source,status). case status of
      Some _ \<Rightarrow> (p,source,status)
    | None \<Rightarrow> (case comma_symbolic_round_receipt p source of (_,terminal,outcome) \<Rightarrow>
        (case outcome of
          Comma_Round_Cross _ \<Rightarrow>
            (p+comma_round_delta terminal,comma_source_continuation_base terminal,None)
        | _ \<Rightarrow> (p,terminal,Some outcome)))),
     comma_writer_duration = (\<lambda>(p,source,status). case status of
      Some _ \<Rightarrow> 0
    | None \<Rightarrow> fst (comma_symbolic_round_receipt p source)),
     comma_writer_point = (\<lambda>(p,source,status) i. case status of
      Some _ \<Rightarrow> comma_chart_value p source
    | None \<Rightarrow> comma_symbolic_round_point p source i)\<rparr>"

lemma comma_source_round_writer_sound:
  "comma_symbolic_writer_action_sound comma_source_writer_value
    comma_source_writer_admitted comma_source_round_writer"
  unfolding comma_symbolic_writer_action_sound_def
proof (intro allI impI)
  fix state
  assume admitted: "comma_source_writer_admitted state"
  obtain p source status where state: "state = (p,source,status)" by (cases state) auto
  have p: "5 \<le> p" and source: "comma_round_admitted source"
    using admitted by (simp_all add: state comma_source_writer_admitted_def)
  show "comma_source_writer_admitted (comma_writer_advance comma_source_round_writer state) \<and>
    comma_writer_point comma_source_round_writer state 0 = comma_source_writer_value state \<and>
    comma_writer_point comma_source_round_writer state
      (comma_writer_duration comma_source_round_writer state) =
      comma_source_writer_value (comma_writer_advance comma_source_round_writer state) \<and>
    (\<forall>i\<le>comma_writer_duration comma_source_round_writer state.
      comma_literal_path i (comma_source_writer_value state) (comma_writer_point comma_source_round_writer state i)
      \<and> comma_literal_path (comma_writer_duration comma_source_round_writer state-i)
        (comma_writer_point comma_source_round_writer state i)
        (comma_source_writer_value (comma_writer_advance comma_source_round_writer state)))"
  proof (cases status)
    case (Some outcome)
    then show ?thesis using p source
      by (simp add: state comma_source_round_writer_def comma_source_writer_admitted_def
        comma_source_writer_value_def comma_literal_path.zero)
  next
    case None
    obtain elapsed terminal outcome where receipt:
      "comma_symbolic_round_receipt p source = (elapsed,terminal,outcome)"
      by (cases "comma_symbolic_round_receipt p source") auto
    have terminal: "comma_round_admitted terminal"
      using comma_symbolic_round_terminal_chart[OF source, of p] receipt by simp
    have cut:
      "comma_literal_path i (comma_chart_value p source) (comma_symbolic_round_point p source i)
      \<and> comma_literal_path (elapsed-i) (comma_symbolic_round_point p source i)
        (comma_chart_value p terminal)" if "i\<le>elapsed" for i
      using comma_symbolic_round_cut_exact[OF source p, of i] that receipt by simp
    have first: "comma_symbolic_round_point p source 0 = comma_chart_value p source"
      using conjunct1[OF cut[of 0]] by (auto elim: comma_literal_path.cases)
    have last: "comma_symbolic_round_point p source elapsed = comma_chart_value p terminal"
      using conjunct2[OF cut[of elapsed]] by (auto elim: comma_literal_path.cases)
    have all_cuts:
      "(\<forall>i\<le>elapsed. comma_literal_path i (comma_chart_value p source)
        (comma_symbolic_round_point p source i) \<and>
      comma_literal_path (elapsed-i) (comma_symbolic_round_point p source i)
        (comma_chart_value p terminal))"
      using cut by blast
    have base_admitted: "comma_round_admitted (comma_source_continuation_base terminal)"
      using terminal by (cases terminal) simp_all
    have base_value: "comma_chart_value (p+comma_round_delta terminal)
        (comma_source_continuation_base terminal) = comma_chart_value p terminal"
      by (cases terminal) (simp_all add: comma_chart_value_def)
    show ?thesis using all_cuts p terminal first last None receipt base_admitted base_value
      by (cases outcome) (simp_all add: state comma_source_round_writer_def
        comma_source_writer_admitted_def comma_source_writer_value_def)
  qed
qed

theorem comma_source_round_writer_dyadic_cuts:
  assumes source: "comma_source_writer_admitted state"
    and bound: "i \<le> comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer) state"
  defines "action \<equiv> comma_symbolic_writer_dyadic k comma_source_round_writer"
  shows "comma_literal_path i (comma_source_writer_value state) (comma_writer_point action state i)"
    and "comma_literal_path (comma_writer_duration action state-i)
      (comma_writer_point action state i)
      (comma_source_writer_value (comma_writer_advance action state))"
  unfolding action_def
  by (rule comma_symbolic_writer_checked_cut
    [OF comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound] source bound])+

ML \<open>
  val checked = @{thms comma_source_round_writer_sound comma_source_round_writer_dyadic_cuts};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source round writer cuts"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in source round writer";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped source round writer" else ();
\<close>
end
