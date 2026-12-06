theory Comma_Ordered_Future
  imports Comma_Future_Graph.Comma_Future_Safety
    Comma_Semantic_Total_Macro.Comma_Semantic_Total_Macro
begin

text \<open>Ordered child projections transport termination and the unique live
slot from checked classes to the physical boundary.\<close>

definition comma_boundary_future_certificate ::
  "(comma_boundary_state \<Rightarrow> bool) \<Rightarrow> bool" where
  "comma_boundary_future_certificate live \<longleftrightarrow>
    (\<forall>q. comma_boundary_valid q \<longrightarrow>
      comma_semantic_macro_defined q \<and>
      (if live q then \<exists>!child. child \<in> set (comma_semantic_total_children q) \<and> live child
       else comma_all_branches_terminate comma_semantic_total_children q))"

lemma comma_future_certificate_defined:
  assumes "comma_boundary_future_certificate live" "comma_boundary_valid q"
  shows "comma_semantic_macro_defined q"
  using assms unfolding comma_boundary_future_certificate_def by blast

lemma comma_future_certificate_choice:
  assumes "comma_boundary_future_certificate live" "comma_boundary_valid q" "live q"
  shows "\<exists>!child. child \<in> set (comma_semantic_total_children q) \<and> live child"
  using assms unfolding comma_boundary_future_certificate_def by (metis if_True)

lemma comma_future_certificate_terminates:
  assumes "comma_boundary_future_certificate live" "comma_boundary_valid q" "\<not> live q"
  shows "comma_all_branches_terminate comma_semantic_total_children q"
  using assms unfolding comma_boundary_future_certificate_def by (metis if_False)

lemma comma_ordered_class_termination:
  assumes certificate: "comma_all_branches_terminate class_children (class_of source)"
    and valid: "admitted source"
    and closed: "\<And>q child. admitted q \<Longrightarrow> child \<in> set (children q) \<Longrightarrow> admitted child"
    and action: "\<And>q. admitted q \<Longrightarrow> map class_of (children q) = class_children (class_of q)"
  shows "comma_all_branches_terminate children source"
proof -
  have transport: "\<And>c q. comma_all_branches_terminate class_children c \<Longrightarrow>
      admitted q \<Longrightarrow> class_of q=c \<Longrightarrow> comma_all_branches_terminate children q"
  proof -
    fix c q
    assume terminates: "comma_all_branches_terminate class_children c"
      and admitted: "admitted q" and class_eq: "class_of q=c"
    from terminates admitted class_eq show "comma_all_branches_terminate children q"
    proof (induction arbitrary: q rule: comma_all_branches_terminate.induct)
      case terminal
      have "children q=[]" using action[OF terminal.prems(1)] terminal.prems(2) terminal.hyps by simp
      then show ?case by (rule comma_all_branches_terminate.terminal)
    next
      case (branch c)
      have image: "map class_of (children q) = class_children c"
        using action[OF branch.prems(1)] branch.prems(2) by simp
      have nonempty: "children q \<noteq> []" using image branch.hyps(1) by auto
      show ?case
      proof (rule comma_all_branches_terminate.branch)
        show "children q \<noteq> []" by (rule nonempty)
      next
        fix child assume child: "child \<in> set (children q)"
        have "class_of child \<in> class_of ` set (children q)" by (rule imageI[OF child])
        then have "class_of child \<in> set (map class_of (children q))" by (simp only: set_map)
        then have target: "class_of child \<in> set (class_children c)" unfolding image .
        have child_valid: "admitted child" by (rule closed[OF branch.prems(1) child])
        show "comma_all_branches_terminate children child"
          by (rule branch.IH[OF target child_valid refl])
      qed
    qed
  qed
  show ?thesis by (rule transport[OF certificate valid refl])
qed

lemma comma_future_certificate_from_ordered_classes:
  assumes defined: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_semantic_macro_defined q"
    and action: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      map class_of (comma_semantic_total_children q) = class_children (class_of q)"
    and losing: "\<And>q. comma_boundary_valid q \<Longrightarrow> \<not> live (class_of q) \<Longrightarrow>
      comma_all_branches_terminate class_children (class_of q)"
    and unique_slot: "\<And>q. comma_boundary_valid q \<Longrightarrow> live (class_of q) \<Longrightarrow>
      length (filter live (class_children (class_of q))) = 1"
  shows "comma_boundary_future_certificate (live \<circ> class_of)"
proof (unfold comma_boundary_future_certificate_def, intro allI impI)
  fix q assume admitted: "comma_boundary_valid q"
  let ?children = "comma_semantic_total_children"
  let ?live = "live \<circ> class_of"
  have classified: "if ?live q then \<exists>!r. r \<in> set (?children q) \<and> ?live r
      else comma_all_branches_terminate ?children q"
  proof (cases "?live q")
    case True
    have align: "filter live (map class_of rows) = map class_of (filter ?live rows)" for rows
      by (induction rows) simp_all
    have slots: "length (filter ?live (?children q)) = 1"
      using unique_slot[OF admitted] True action[OF admitted] align[of "?children q"] by simp
    obtain child where one: "filter ?live (?children q) = [child]"
      using slots by (cases "filter ?live (?children q)") auto
    have keep: "(r \<in> set (?children q) \<and> ?live r) = (r \<in> set (filter ?live (?children q)))" for r
      by (simp only: set_filter mem_Collect_eq)
    have only: "(r \<in> set (?children q) \<and> ?live r) = (r=child)" for r
      unfolding keep[of r] one by simp
    have "\<exists>!r. r \<in> set (?children q) \<and> ?live r"
      by (rule ex1I[of _ child]) (use only in blast)+
    then show ?thesis using True by simp
  next
    case False
    have dead: "comma_all_branches_terminate class_children (class_of q)"
      using losing[OF admitted] False by simp
    have closed: "\<And>q child. comma_boundary_valid q \<Longrightarrow>
        child \<in> set (?children q) \<Longrightarrow> comma_boundary_valid child"
      using comma_semantic_total_children_valid[OF defined] by blast
    have "comma_all_branches_terminate ?children q"
      by (rule comma_ordered_class_termination[where children=comma_semantic_total_children
        and class_children=class_children and class_of=class_of
        and source=q and admitted=comma_boundary_valid, OF dead admitted closed action])
    then show ?thesis using False by simp
  qed
  show "comma_semantic_macro_defined q \<and> (if ?live q
      then \<exists>!r. r \<in> set (?children q) \<and> ?live r
      else comma_all_branches_terminate ?children q)"
    by (rule conjI[OF defined[OF admitted] classified])
qed

ML \<open>
  val facts = @{thms comma_future_certificate_defined comma_future_certificate_choice
    comma_future_certificate_terminates comma_ordered_class_termination
    comma_future_certificate_from_ordered_classes};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered physical future laws" facts;
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Ordered future depends on an oracle or skipped proof";
\<close>

end
