theory Comma_Scoped_Physical_Termination
  imports Comma_Ordered_Future.Comma_Ordered_Future
    Comma_Semantic_Branch_Induction.Comma_Semantic_Branch_Induction
    Comma_CRT_Class_Zero_Isolate.Comma_CRT_Class_Zero_Isolate
begin

text \<open>Only the admitted descendant domain needs source-issued ordered actions.\<close>

theorem comma_scoped_class_physical_termination:
  assumes root: "admitted q"
    and valid: "\<And>x. admitted x \<Longrightarrow> comma_boundary_valid x"
    and defined: "\<And>x. admitted x \<Longrightarrow> comma_semantic_macro_defined x"
    and closed: "\<And>x y. admitted x \<Longrightarrow> y \<in> set (comma_semantic_total_children x) \<Longrightarrow> admitted y"
    and action: "\<And>x. admitted x \<Longrightarrow> map class_of (comma_semantic_total_children x) = class_children (class_of x)"
    and receipt: "comma_all_branches_terminate class_children (class_of q)"
  shows "comma_semantic_boundary_terminates q"
proof -
  have tree: "comma_all_branches_terminate comma_semantic_total_children q"
    by (rule comma_ordered_class_termination[where admitted=admitted and source=q
          and class_of=class_of and class_children=class_children
          and children=comma_semantic_total_children])
       (rule receipt, rule root, erule (1) closed, erule action)
  have transfer: "\<And>x. comma_all_branches_terminate comma_semantic_total_children x \<Longrightarrow>
      admitted x \<Longrightarrow> comma_semantic_boundary_terminates x"
  proof -
    fix x assume tree: "comma_all_branches_terminate comma_semantic_total_children x" and "admitted x"
    then show "comma_semantic_boundary_terminates x"
    proof (induction rule: comma_all_branches_terminate.induct)
      case (terminal x)
      have v: "comma_boundary_valid x" by (rule valid[OF terminal.prems])
      have d: "comma_semantic_macro_defined x" by (rule defined[OF terminal.prems])
      show ?case
      proof (cases "comma_semantic_total_macro x")
        case (Comma_Landmine_At delta)
        show ?thesis by (rule comma_semantic_boundary_terminates.terminal[OF v d Comma_Landmine_At])
      next
        case (Comma_Fork_At digit delta)
        then show ?thesis using terminal.hyps by (simp add: comma_semantic_total_children_def)
      qed
    next
      case (branch x)
      have v: "comma_boundary_valid x" by (rule valid[OF branch.prems])
      have d: "comma_semantic_macro_defined x" by (rule defined[OF branch.prems])
      show ?case
      proof (cases "comma_semantic_total_macro x")
        case (Comma_Landmine_At delta)
        show ?thesis by (rule comma_semantic_boundary_terminates.terminal[OF v d Comma_Landmine_At])
      next
        case (Comma_Fork_At digit delta)
        show ?thesis
        proof (rule comma_semantic_boundary_terminates.branch[OF v d Comma_Fork_At])
          fix child assume child: "child \<in> set (comma_semantic_total_children x)"
          show "comma_semantic_boundary_terminates child"
            by (rule branch.IH[OF child closed[OF branch.prems child]])
        qed
      qed
    qed
  qed
  show ?thesis by (rule transfer[OF tree root])
qed

lemma comma_scoped_bad_projection_refused:
  "map (\<lambda>_::nat. 0) [1] \<noteq> ([]::nat list)"
  by simp

lemma comma_scoped_n2_landmine_control:
  assumes phase: "r < 924"
    and guard: "comma_summary_clock_of r \<in> comma_crt_box [{1,3},{1},{1},{1}]"
  shows "comma_semantic_boundary_terminates (Comma_N,2,r)"
proof -
  have sem: "comma_boundary_summary_semantics (Comma_N,2,r) (Comma_Landmine_At 0)"
    by (rule comma_crt_class_zero_isolate(9)[OF phase guard])
  have valid: "comma_boundary_valid (Comma_N,2,r)"
    using phase by (simp add: comma_boundary_valid_def)
  have defined: "comma_semantic_macro_defined (Comma_N,2,r)"
    using sem by (auto simp: comma_semantic_macro_defined_def)
  have outcome: "comma_semantic_total_macro (Comma_N,2,r) = Comma_Landmine_At 0"
    by (rule comma_semantic_total_macro_agrees[OF sem])
  have children: "comma_semantic_total_children (Comma_N,2,r) = []"
    by (simp add: comma_semantic_total_children_def outcome)
  have class_receipt: "comma_all_branches_terminate (\<lambda>_::nat. []) 0"
    by (rule comma_all_branches_terminate.terminal) simp
  show ?thesis
    by (rule comma_scoped_class_physical_termination[where admitted="(=) (Comma_N,2,r)"
          and class_of="\<lambda>_. 0::nat" and class_children="\<lambda>_. []", OF _ _ _ _ _ class_receipt])
       (use valid defined children in auto)
qed

ML \<open>
  val checked = @{thms comma_scoped_class_physical_termination comma_scoped_bad_projection_refused
    comma_scoped_n2_landmine_control};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Scoped physical termination" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Scoped physical termination depends on an oracle or skipped proof";
\<close>
end
