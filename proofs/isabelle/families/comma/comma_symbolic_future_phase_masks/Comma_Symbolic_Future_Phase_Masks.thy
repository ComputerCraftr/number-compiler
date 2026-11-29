theory Comma_Symbolic_Future_Phase_Masks
  imports Comma_Symbolic_Future_Ordered_Slots.Comma_Symbolic_Future_Ordered_Slots
begin

text \<open>Abstract finite phase masks are kept separate from their eventual DAG
issuer.  Their exact support and outcome meanings are premises, not new
axioms or an alternative source authority.  The two inclusions below are
separate: swapping the physical North and Zero slots cannot satisfy them in
general.\<close>

definition comma_m204_phase_shift_preimage :: "nat \<Rightarrow> nat set \<Rightarrow> nat set" where
  "comma_m204_phase_shift_preimage n target =
    {p \<in> {0..<924}. (p+n) mod 924 \<in> target}"

definition comma_m204_phase_mask_certificate ::
  "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set) \<Rightarrow>
   (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_guarded_decade \<Rightarrow> nat set) \<Rightarrow> bool" where
  "comma_m204_phase_mask_certificate support outcome \<longleftrightarrow>
    (\<forall>kind a. 2 \<le> a \<and> a \<le> 9 \<longrightarrow>
      {0..<924} \<subseteq> (\<Union>cid<4716. support kind a cid) \<and>
      {0..<924} \<subseteq> (\<Union>n<33. outcome kind a (Comma_Guarded_Stop n Comma_Terminal_Landmine) \<union>
        (\<Union>b\<in>{2..9}. outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b)))) \<and>
      (\<forall>cid<4716. \<forall>n<33.
        (support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n Comma_Terminal_Landmine) \<noteq> {} \<longrightarrow>
          comma_m204_graph_children cid = []) \<and>
        (\<forall>b\<in>{2..9}.
          support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b)) \<noteq> {} \<longrightarrow>
          (\<exists>north zero. comma_m204_graph_children cid = [north,zero] \<and>
            support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))
              \<subseteq> comma_m204_phase_shift_preimage n (support Comma_N b north) \<and>
            support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))
              \<subseteq> comma_m204_phase_shift_preimage n (support Comma_Z b zero)))))"

definition comma_m204_exact_phase_support ::
  "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "comma_m204_exact_phase_support kind a cid =
    {p \<in> {0..<924}. comma_symbolic_future_class comma_m204_candidate_nodes
      comma_m204_candidate_roots (kind,a,p) = Some cid}"

lemma comma_m204_phase_support_crt:
  assumes digit: "2 \<le> a" "a \<le> 9"
  shows "p \<in> comma_m204_exact_phase_support kind a cid \<longleftrightarrow>
    p < 924 \<and> comma_crt_mdd_eval_project [3,4,7,11] comma_m204_candidate_nodes
      (\<lambda>_. p) (comma_m204_candidate_roots !
        (case kind of Comma_N \<Rightarrow> a-2 | Comma_Z \<Rightarrow> 8+(a-2)))
      (\<lambda>label. label = cid) = Some True"
  using digit comma_m204_candidate_roots_bounded(1)
  by (auto simp: comma_m204_exact_phase_support_def comma_symbolic_future_class_def
      comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_project_true_iff)

theorem comma_m204_phase_mask_terminal_check:
  fixes support :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set"
    and outcome :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_guarded_decade \<Rightarrow> nat set"
    and stop :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> comma_guarded_decade"
  assumes cert: "comma_m204_phase_mask_certificate support outcome"
    and support: "\<And>kind a cid p. p < 924 \<Longrightarrow>
      p \<in> support kind a cid \<longleftrightarrow>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    and outcome: "\<And>kind a action p. p < 924 \<Longrightarrow>
      p \<in> outcome kind a action \<longleftrightarrow> stop kind a p = action"
    and digit: "2 \<le> a" "a \<le> 9" and phase: "p < 924"
  shows "comma_m204_source_terminal_class_check (kind,a,p) (stop kind a p)"
proof -
  note family = cert[unfolded comma_m204_phase_mask_certificate_def,
    rule_format, where kind=kind and a=a, OF conjI[OF digit]]
  have source_subset: "{0..<924} \<subseteq> (\<Union>cid<4716. support kind a cid)"
    by (rule conjunct1[OF family])
  have outcome_subset: "{0..<924} \<subseteq> (\<Union>n<33. outcome kind a (Comma_Guarded_Stop n Comma_Terminal_Landmine) \<union>
        (\<Union>b\<in>{2..9}. outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))))"
    by (rule conjunct1[OF conjunct2[OF family]])
  note clauses = conjunct2[OF conjunct2[OF family]]
  have phase_member: "p \<in> {0..<924}" using phase by simp
  have source_cover: "p \<in> (\<Union>cid<4716. support kind a cid)"
    by (rule subsetD[OF source_subset phase_member])
  then obtain cid where cid: "cid < 4716" "p \<in> support kind a cid" by auto
  have source: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    using cid support[where kind=kind and a=a and cid=cid, OF phase] by blast
  have valid: "comma_boundary_valid (kind,a,p)"
    using digit phase by (simp add: comma_boundary_valid_def)
  have outcome_cover: "p \<in> (\<Union>n<33. outcome kind a (Comma_Guarded_Stop n Comma_Terminal_Landmine) \<union>
        (\<Union>b\<in>{2..9}. outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))))"
    by (rule subsetD[OF outcome_subset phase_member])
  then obtain n where n: "n < 33" and event:
    "p \<in> outcome kind a (Comma_Guarded_Stop n Comma_Terminal_Landmine) \<or>
      (\<exists>b\<in>{2..9}. p \<in> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b)))" by auto
  show ?thesis
  proof (cases "p \<in> outcome kind a (Comma_Guarded_Stop n Comma_Terminal_Landmine)")
    case True
    note clause = clauses[rule_format, where cid=cid and n=n, OF cid(1) n]
    have nonempty: "support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n Comma_Terminal_Landmine) \<noteq> {}"
      using cid(2) True by blast
    have row: "comma_m204_graph_children cid = []"
      using conjunct1[OF clause] nonempty by (rule mp)
    have act: "stop kind a p = Comma_Guarded_Stop n Comma_Terminal_Landmine"
      using outcome[where kind=kind and a=a and action="Comma_Guarded_Stop n Comma_Terminal_Landmine", OF phase] True by blast
    show ?thesis using valid source row act
      by (simp add: comma_m204_source_terminal_class_check_def)
  next
    case False
    then obtain b where b: "b \<in> {2..9}" and ev:
      "p \<in> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))" using event by blast
    note clause = clauses[rule_format, where cid=cid and n=n, OF cid(1) n]
    note fork_clause = conjunct2[OF clause, rule_format, where b=b, OF b]
    have in_both: "p \<in> support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))"
      using cid(2) ev by blast
    have nonempty: "support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b)) \<noteq> {}"
      using in_both by blast
    obtain north zero where row: "comma_m204_graph_children cid = [north,zero]"
      and north_subset: "support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))
        \<subseteq> comma_m204_phase_shift_preimage n (support Comma_N b north)"
      and zero_subset: "support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n (Comma_Terminal_Fork b))
        \<subseteq> comma_m204_phase_shift_preimage n (support Comma_Z b zero)"
      using fork_clause nonempty by blast
    have north_mask: "p \<in> comma_m204_phase_shift_preimage n (support Comma_N b north)"
      by (rule subsetD[OF north_subset in_both])
    have zero_mask: "p \<in> comma_m204_phase_shift_preimage n (support Comma_Z b zero)"
      by (rule subsetD[OF zero_subset in_both])
    have shift: "(p+n) mod 924 < 924" by simp
    have north: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
      (Comma_N,b,(p+n) mod 924) = Some north"
      using north_mask support[where kind=Comma_N and a=b and cid=north, OF shift]
      by (auto simp: comma_m204_phase_shift_preimage_def)
    have zero: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
      (Comma_Z,b,(p+n) mod 924) = Some zero"
      using zero_mask support[where kind=Comma_Z and a=b and cid=zero, OF shift]
      by (auto simp: comma_m204_phase_shift_preimage_def)
    have act: "stop kind a p = Comma_Guarded_Stop n (Comma_Terminal_Fork b)"
      using outcome[where kind=kind and a=a and action="Comma_Guarded_Stop n (Comma_Terminal_Fork b)", OF phase] ev by blast
    show ?thesis using valid source north zero row act
      by (simp add: comma_m204_source_terminal_class_check_def comma_m204_source_fork_class_check_def)
  qed
qed

theorem comma_m204_mask_checked_source_locale:
  fixes support :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set"
    and outcome :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_guarded_decade \<Rightarrow> nat set"
    and stop :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> comma_guarded_decade"
  assumes graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and cert: "comma_m204_phase_mask_certificate support outcome"
    and support: "\<And>kind a cid p. p < 924 \<Longrightarrow>
      p \<in> support kind a cid \<longleftrightarrow>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    and outcome: "\<And>kind a action p. p < 924 \<Longrightarrow>
      p \<in> outcome kind a action \<longleftrightarrow> stop kind a p = action"
  shows "comma_symbolic_future_source {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots
    comma_boundary_valid comma_m204_boundary_class
      (\<lambda>q. comma_symbolic_boundary_slots q (case q of (kind,a,p) \<Rightarrow> stop kind a p))"
proof (rule comma_m204_checked_source_locale[OF graph])
  fix q assume valid: "comma_boundary_valid q"
  obtain kind a p where q: "q = (kind,a,p)" by (cases q) auto
  have digit: "2 \<le> a" "a \<le> 9" and phase: "p < 924"
    using valid by (simp_all add: q comma_boundary_valid_def)
  show "comma_m204_source_terminal_class_check q
      (case q of (kind,a,p) \<Rightarrow> stop kind a p)"
    unfolding q using comma_m204_phase_mask_terminal_check[OF cert support outcome digit phase] by simp
qed

text \<open>A proposed class control is authenticated by every actual terminal
intersection, independently of its elapsed decade count. This additional
check does not assume the proposed controls are correct.\<close>

definition comma_m204_phase_control_certificate ::
  "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set) \<Rightarrow>
   (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_guarded_decade \<Rightarrow> nat set) \<Rightarrow>
   (nat \<Rightarrow> comma_decade_terminal) \<Rightarrow> bool" where
  "comma_m204_phase_control_certificate support outcome control \<longleftrightarrow>
    comma_m204_phase_mask_certificate support outcome \<and>
    (\<forall>kind a cid n terminal. 2 \<le> a \<and> a \<le> 9 \<and> cid < 4716 \<and> n < 33 \<longrightarrow>
      support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n terminal) \<noteq> {} \<longrightarrow>
      control cid = terminal)"

lemma comma_m204_phase_control_base:
  "comma_m204_phase_control_certificate support outcome control \<Longrightarrow>
    comma_m204_phase_mask_certificate support outcome"
  by (simp add: comma_m204_phase_control_certificate_def)

theorem comma_m204_phase_control_exact:
  fixes support :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set"
    and outcome :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_guarded_decade \<Rightarrow> nat set"
    and stop :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> comma_guarded_decade"
    and control :: "nat \<Rightarrow> comma_decade_terminal"
  assumes cert: "comma_m204_phase_control_certificate support outcome control"
    and support: "\<And>kind a cid p. p < 924 \<Longrightarrow>
      p \<in> support kind a cid \<longleftrightarrow>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    and outcome: "\<And>kind a action p. p < 924 \<Longrightarrow>
      p \<in> outcome kind a action \<longleftrightarrow> stop kind a p = action"
    and digit: "2 \<le> a" "a \<le> 9" and cid: "cid < 4716"
    and phase: "p < 924" and elapsed: "n < 33"
    and source: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    and terminal: "stop kind a p = Comma_Guarded_Stop n terminal"
  shows "control cid = terminal"
proof -
  have source_member: "p \<in> support kind a cid"
    using support[where kind=kind and a=a and cid=cid, OF phase] source by blast
  have outcome_member: "p \<in> outcome kind a (Comma_Guarded_Stop n terminal)"
    using outcome[where kind=kind and a=a and action="Comma_Guarded_Stop n terminal", OF phase] terminal by blast
  have nonempty: "support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n terminal) \<noteq> {}"
    using source_member outcome_member by blast
  have checks: "\<forall>kind a cid n terminal. 2 \<le> a \<and> a \<le> 9 \<and> cid < 4716 \<and> n < 33 \<longrightarrow>
      support kind a cid \<inter> outcome kind a (Comma_Guarded_Stop n terminal) \<noteq> {} \<longrightarrow>
      control cid = terminal"
    using cert unfolding comma_m204_phase_control_certificate_def by (rule conjunct2)
  show ?thesis
    using checks[rule_format, where kind=kind and a=a and cid=cid and n=n and terminal=terminal] digit cid elapsed nonempty by blast
qed

theorem comma_m204_phase_control_equal:
  assumes cert: "comma_m204_phase_control_certificate support outcome control"
    and support: "\<And>kind a cid p. p < 924 \<Longrightarrow>
      p \<in> support kind a cid \<longleftrightarrow>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    and outcome: "\<And>kind a action p. p < 924 \<Longrightarrow>
      p \<in> outcome kind a action \<longleftrightarrow> stop kind a p = action"
    and digit: "2 \<le> a" "a \<le> 9" "2 \<le> a'" "a' \<le> 9"
    and cid: "cid < 4716" and phase: "p < 924" "p' < 924"
    and elapsed: "n < 33" "n' < 33"
    and source: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
      "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind',a',p') = Some cid"
    and terminal: "stop kind a p = Comma_Guarded_Stop n terminal"
      "stop kind' a' p' = Comma_Guarded_Stop n' terminal'"
  shows "terminal = terminal'"
proof -
  have first: "control cid = terminal"
    by (rule comma_m204_phase_control_exact[OF cert support outcome digit(1,2) cid phase(1) elapsed(1) source(1) terminal(1)])
  have second: "control cid = terminal'"
    by (rule comma_m204_phase_control_exact[OF cert support outcome digit(3,4) cid phase(2) elapsed(2) source(2) terminal(2)])
  show ?thesis using first second by simp
qed

ML \<open>
  val checked = @{thms comma_m204_phase_support_crt comma_m204_phase_mask_terminal_check
    comma_m204_mask_checked_source_locale comma_m204_phase_control_base
    comma_m204_phase_control_exact comma_m204_phase_control_equal};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 exact phase mask certificate" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "M204 phase masks"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
