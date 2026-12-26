theory Comma_CRT_Source_Indexed_Bridge
  imports Comma_CRT_Source_Head_Projection.Comma_CRT_Source_Head_Projection
    Comma_CRT_Source_Indexed_Transport.Comma_CRT_Source_Indexed_Transport
begin

text \<open>The source control grammar already covers every valid boundary
head and physical phase. This bridge consumes its actual source projection;
the indexed row binding is still required for the chosen head. Neither that
binding nor a closed Future certificate follows from first-control coverage.\<close>

theorem comma_crt_registered_source_indexed_transport:
  fixes payloads :: "comma_future_indexed_action_payload list"
  assumes valid: "comma_boundary_valid q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and binding: "comma_future_head_row_binding (comma_future_indexed_action_rows payloads)
      class_reader (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"
  shows "comma_future_reader_class_of class_reader q < length payloads"
    "comma_future_reader_output_at
        (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q =
      Some (fst (payloads ! comma_future_reader_class_of class_reader q))"
    "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads))
      (comma_future_reader_class_of class_reader q) =
      Some (snd (payloads ! comma_future_reader_class_of class_reader q))"
    "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children q) =
      comma_future_ordered_children
        (\<lambda>_. snd (snd (payloads ! comma_future_reader_class_of class_reader q)))
        (comma_future_reader_class_of class_reader q)"
proof -
  have projection: "comma_crt_projected_head_readout summary
      (comma_crt_source_control_reader comma_crt_checked_head_controls)
      (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"
    by (rule comma_crt_source_head_projection[OF valid])
  show "comma_future_reader_class_of class_reader q < length payloads"
    by (rule comma_crt_indexed_physical_head_transport(1)[OF valid checked projection binding]; simp)
  show "comma_future_reader_output_at
        (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q =
      Some (fst (payloads ! comma_future_reader_class_of class_reader q))"
    by (rule comma_crt_indexed_physical_head_transport(2)[OF valid checked projection binding]; simp)
  show "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads))
      (comma_future_reader_class_of class_reader q) =
      Some (snd (payloads ! comma_future_reader_class_of class_reader q))"
    by (rule comma_crt_indexed_physical_head_transport(3)[OF valid checked projection binding]; simp)
  show "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children q) =
      comma_future_ordered_children
        (\<lambda>_. snd (snd (payloads ! comma_future_reader_class_of class_reader q)))
        (comma_future_reader_class_of class_reader q)"
    by (rule comma_crt_indexed_physical_head_transport(4)[OF valid checked projection binding]; simp)
qed

text \<open>The registered source also issues the controls of every actual
ordered child. Their phase is the physical parent phase shifted by the
source outcome, not a copied parent clock or an inferred class key.\<close>

theorem comma_crt_registered_ordered_child_sources:
  assumes valid: "comma_boundary_valid q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
  shows "\<And>child. child \<in> set (comma_semantic_total_children q) \<Longrightarrow>
      comma_boundary_valid child"
    "\<And>child. child \<in> set (comma_semantic_total_children q) \<Longrightarrow>
      comma_crt_projected_head_readout summary
        (comma_crt_source_control_reader comma_crt_checked_head_controls)
        (comma_crt_source_output_reader summary comma_crt_checked_head_controls) child"
    "map (\<lambda>(kind,digit,phase). comma_crt_source_control_reader
        comma_crt_checked_head_controls kind digit (comma_summary_clock_of phase))
      (comma_semantic_total_children q) =
      (let clock = comma_summary_clock_of (snd (snd q)) in
        case comma_semantic_total_macro q of
          Comma_Landmine_At delta \<Rightarrow> []
        | Comma_Fork_At digit delta \<Rightarrow>
          [comma_crt_source_control_reader comma_crt_checked_head_controls Comma_N digit
            (comma_crt_shifted_clock (int delta) clock),
           comma_crt_source_control_reader comma_crt_checked_head_controls Comma_Z digit
            (comma_crt_shifted_clock (int delta) clock)])"
proof -
  have defined: "comma_semantic_macro_defined q"
    using comma_semantic_total_boundary_checked[OF checked valid]
    unfolding comma_semantic_macro_defined_def by blast
  have children: "set (comma_semantic_total_children q) \<subseteq> {r. comma_boundary_valid r}"
    by (rule comma_semantic_total_children_valid[OF defined valid])
  show "comma_boundary_valid child" if "child \<in> set (comma_semantic_total_children q)" for child
    using children that by blast
  show "comma_crt_projected_head_readout summary
        (comma_crt_source_control_reader comma_crt_checked_head_controls)
        (comma_crt_source_output_reader summary comma_crt_checked_head_controls) child"
    if "child \<in> set (comma_semantic_total_children q)" for child
    by (rule comma_crt_source_head_projection) (use children that in blast)
  show "map (\<lambda>(kind,digit,phase). comma_crt_source_control_reader
        comma_crt_checked_head_controls kind digit (comma_summary_clock_of phase))
      (comma_semantic_total_children q) =
      (let clock = comma_summary_clock_of (snd (snd q)) in
        case comma_semantic_total_macro q of
          Comma_Landmine_At delta \<Rightarrow> []
        | Comma_Fork_At digit delta \<Rightarrow>
          [comma_crt_source_control_reader comma_crt_checked_head_controls Comma_N digit
            (comma_crt_shifted_clock (int delta) clock),
           comma_crt_source_control_reader comma_crt_checked_head_controls Comma_Z digit
            (comma_crt_shifted_clock (int delta) clock)])"
    by (rule comma_boundary_children_crt_order[OF refl])
qed

text \<open>Successive relations distinguish physical states by their actual
source output and by their complete, ordered semantic children. This is a
descending approximation; it does not assume an indexed class or a row
binding. Finiteness proves stabilization, but the live bit and a usable
resource bound are separate obligations.\<close>

definition comma_crt_physical_label where
  "comma_crt_physical_label summary q =
    comma_future_reader_output_at
      (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"

primrec comma_crt_physical_refinement where
  "comma_crt_physical_refinement summary 0 =
    {(q,r). comma_boundary_valid q \<and> comma_boundary_valid r \<and>
      comma_crt_physical_label summary q = comma_crt_physical_label summary r}"
| "comma_crt_physical_refinement summary (Suc n) =
    {(q,r) \<in> comma_crt_physical_refinement summary n.
      list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
        (comma_semantic_total_children q) (comma_semantic_total_children r)}"

lemma comma_crt_physical_refinement_descends:
  "comma_crt_physical_refinement summary (Suc n) \<subseteq>
    comma_crt_physical_refinement summary n"
  by auto

lemma comma_crt_physical_refinement_valid:
  assumes "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_boundary_valid q" "comma_boundary_valid r"
  using assms
  by (induction n) auto

lemma comma_crt_physical_refinement_label:
  assumes "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_crt_physical_label summary q = comma_crt_physical_label summary r"
  using assms by (induction n) auto

lemma comma_crt_physical_refinement_stable_ordered:
  assumes stable: "comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n"
    and member: "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_crt_physical_label summary q = comma_crt_physical_label summary r"
    "list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
  using comma_crt_physical_refinement_label[OF member] stable member by auto

lemma comma_crt_valid_states_finite:
  "finite {q :: comma_boundary_state. comma_boundary_valid q}"
  by (subst comma_boundary_states_set[symmetric], rule finite_set)

lemma comma_crt_physical_refinement_finite:
  "finite (comma_crt_physical_refinement summary n)"
proof -
  have subset: "comma_crt_physical_refinement summary n \<subseteq>
      {q. comma_boundary_valid q} \<times> {q. comma_boundary_valid q}"
    using comma_crt_physical_refinement_valid by auto
  have "finite ({q. comma_boundary_valid q} \<times> {q. comma_boundary_valid q})"
    using comma_crt_valid_states_finite by simp
  then show ?thesis by (rule finite_subset[OF subset])
qed

lemma comma_crt_physical_refinement_stabilizes:
  "\<exists>n. comma_crt_physical_refinement summary (Suc n) =
    comma_crt_physical_refinement summary n"
proof (rule ccontr)
  assume no: "\<not> (\<exists>n. comma_crt_physical_refinement summary (Suc n) =
    comma_crt_physical_refinement summary n)"
  have strict: "card (comma_crt_physical_refinement summary (Suc n)) <
      card (comma_crt_physical_refinement summary n)" for n
  proof -
    have "comma_crt_physical_refinement summary (Suc n) <
        comma_crt_physical_refinement summary n"
      using comma_crt_physical_refinement_descends[of summary n] no by auto
    then show ?thesis
      by (rule psubset_card_mono[OF comma_crt_physical_refinement_finite])
  qed
  have bound: "card (comma_crt_physical_refinement summary n) + n \<le>
      card (comma_crt_physical_refinement summary 0)" for n
  proof (induction n)
    case 0 show ?case by simp
  next
    case (Suc n) show ?case using Suc.IH strict[of n] by arith
  qed
  show False using bound[of "Suc (card (comma_crt_physical_refinement summary 0))"] by simp
qed

theorem comma_crt_physical_stable_congruence:
  "\<exists>n. \<forall>q r. (q,r) \<in> comma_crt_physical_refinement summary n \<longrightarrow>
    comma_crt_physical_label summary q = comma_crt_physical_label summary r \<and>
    list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
proof -
  obtain n where stable: "comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n"
    using comma_crt_physical_refinement_stabilizes[of summary] by blast
  show ?thesis
  proof (rule exI[of _ n], intro allI impI)
    fix q r
    assume member: "(q,r) \<in> comma_crt_physical_refinement summary n"
    show "comma_crt_physical_label summary q = comma_crt_physical_label summary r \<and>
        list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
          (comma_semantic_total_children q) (comma_semantic_total_children r)"
      by (rule conjI[OF comma_crt_physical_refinement_stable_ordered(1)[OF stable member]
          comma_crt_physical_refinement_stable_ordered(2)[OF stable member]])
  qed
qed

lemma comma_crt_physical_refinement_symmetric:
  assumes "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "(r,q) \<in> comma_crt_physical_refinement summary n"
  using assms
  by (induction n arbitrary: q r)
    (auto simp: list_all2_conv_all_nth)

lemma comma_crt_physical_related_child:
  assumes stable: "comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n"
    and related: "(q,r) \<in> comma_crt_physical_refinement summary n"
    and child: "r' \<in> set (comma_semantic_total_children r)"
  shows "\<exists>q' \<in> set (comma_semantic_total_children q).
    (q',r') \<in> comma_crt_physical_refinement summary n"
proof -
  have ordered: "list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
    by (rule comma_crt_physical_refinement_stable_ordered(2)[OF stable related])
  obtain i where index: "i < length (comma_semantic_total_children r)"
    and at_index: "comma_semantic_total_children r ! i = r'"
    using child by (auto simp: in_set_conv_nth)
  have lengths: "length (comma_semantic_total_children q) =
      length (comma_semantic_total_children r)"
    by (rule list_all2_lengthD[OF ordered])
  have left: "comma_semantic_total_children q ! i \<in>
      set (comma_semantic_total_children q)"
    using index lengths by (intro nth_mem) simp
  have pair: "(comma_semantic_total_children q ! i, r') \<in>
      comma_crt_physical_refinement summary n"
    using list_all2_nthD[OF ordered, of i] index lengths at_index by simp
  show ?thesis using left pair by blast
qed

lemma comma_crt_physical_related_termination:
  assumes stable: "comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n"
    and terminated: "comma_all_branches_terminate comma_semantic_total_children q"
    and related: "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_all_branches_terminate comma_semantic_total_children r"
  using terminated related
proof (induction arbitrary: r rule: comma_all_branches_terminate.induct)
  case (terminal q)
  have ordered: "list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
    by (rule comma_crt_physical_refinement_stable_ordered(2)[OF stable terminal.prems])
  have "comma_semantic_total_children r = []" using ordered terminal.hyps by simp
  then show ?case by (rule comma_all_branches_terminate.terminal)
next
  case (branch q)
  show ?case
  proof (cases "comma_semantic_total_children r = []")
    case True
    then show ?thesis by (rule comma_all_branches_terminate.terminal)
  next
    case False
    show ?thesis
    proof (rule comma_all_branches_terminate.branch[where
        children=comma_semantic_total_children and q=r, OF False])
      fix r' assume child: "r' \<in> set (comma_semantic_total_children r)"
      obtain q' where q': "q' \<in> set (comma_semantic_total_children q)"
        "(q',r') \<in> comma_crt_physical_refinement summary n"
        using comma_crt_physical_related_child[OF stable branch.prems child] by blast
      show "comma_all_branches_terminate comma_semantic_total_children r'"
        by (rule branch.IH[OF q'])
    qed
  qed
qed

theorem comma_crt_physical_related_live_dead:
  assumes stable: "comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n"
    and related: "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_all_branches_terminate comma_semantic_total_children q \<longleftrightarrow>
    comma_all_branches_terminate comma_semantic_total_children r"
proof
  assume "comma_all_branches_terminate comma_semantic_total_children q"
  then show "comma_all_branches_terminate comma_semantic_total_children r"
    by (rule comma_crt_physical_related_termination[OF stable _ related])
next
  assume "comma_all_branches_terminate comma_semantic_total_children r"
  moreover have "(r,q) \<in> comma_crt_physical_refinement summary n"
    by (rule comma_crt_physical_refinement_symmetric[OF related])
  ultimately show "comma_all_branches_terminate comma_semantic_total_children q"
    by (rule comma_crt_physical_related_termination[OF stable])
qed

lemma comma_crt_physical_refinement_refl:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "(q,q) \<in> comma_crt_physical_refinement summary n"
  using valid
proof (induction n arbitrary: q)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have defined: "comma_semantic_macro_defined q"
    using comma_semantic_total_boundary_checked[OF checked Suc.prems]
    unfolding comma_semantic_macro_defined_def by blast
  have children: "\<And>r. r \<in> set (comma_semantic_total_children q) \<Longrightarrow>
      comma_boundary_valid r"
    using comma_semantic_total_children_valid[OF defined Suc.prems] by blast
  show ?case using Suc.IH[OF Suc.prems] Suc.IH children
    by (simp add: list_all2_same)
qed

lemma comma_crt_physical_refinement_trans:
  assumes "(q,r) \<in> comma_crt_physical_refinement summary n"
    "(r,s) \<in> comma_crt_physical_refinement summary n"
  shows "(q,s) \<in> comma_crt_physical_refinement summary n"
  using assms
proof (induction n arbitrary: q r s)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have qr: "(q,r) \<in> comma_crt_physical_refinement summary n"
    and rs: "(r,s) \<in> comma_crt_physical_refinement summary n"
    and left: "list_all2 (\<lambda>x y. (x,y) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
    and right: "list_all2 (\<lambda>x y. (x,y) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children r) (comma_semantic_total_children s)"
    using Suc.prems by auto
  have base: "(q,s) \<in> comma_crt_physical_refinement summary n"
    by (rule Suc.IH[OF qr rs])
  have lengths: "length (comma_semantic_total_children q) =
      length (comma_semantic_total_children s)"
    using list_all2_lengthD[OF left] list_all2_lengthD[OF right] by simp
  have point: "(comma_semantic_total_children q ! i, comma_semantic_total_children s ! i)
      \<in> comma_crt_physical_refinement summary n"
    if bound: "i < length (comma_semantic_total_children q)" for i
  proof -
    have left_pair: "(comma_semantic_total_children q ! i,
        comma_semantic_total_children r ! i) \<in> comma_crt_physical_refinement summary n"
      by (rule list_all2_nthD[OF left bound])
    have rb: "i < length (comma_semantic_total_children r)"
      using bound list_all2_lengthD[OF left] by simp
    have right_pair: "(comma_semantic_total_children r ! i,
        comma_semantic_total_children s ! i) \<in> comma_crt_physical_refinement summary n"
      by (rule list_all2_nthD[OF right rb])
    show ?thesis by (rule Suc.IH[OF left_pair right_pair])
  qed
  have ordered: "list_all2 (\<lambda>x y. (x,y) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children q) (comma_semantic_total_children s)"
    using lengths point by (simp add: list_all2_conv_all_nth)
  show ?case using base ordered by simp
qed

lemma comma_crt_physical_refinement_equiv:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
  shows "equiv {q. comma_boundary_valid q} (comma_crt_physical_refinement summary n)"
proof (rule equivI)
  show "comma_crt_physical_refinement summary n \<subseteq>
      {q. comma_boundary_valid q} \<times> {q. comma_boundary_valid q}"
    using comma_crt_physical_refinement_valid[where summary=summary and n=n] by auto
  show "refl_on {q. comma_boundary_valid q} (comma_crt_physical_refinement summary n)"
    unfolding refl_on_def using comma_crt_physical_refinement_refl[OF checked, where n=n] by auto
  show "sym (comma_crt_physical_refinement summary n)"
    unfolding sym_def using comma_crt_physical_refinement_symmetric[where summary=summary and n=n]
    by blast
  show "trans (comma_crt_physical_refinement summary n)"
    unfolding trans_def using comma_crt_physical_refinement_trans[where summary=summary and n=n]
    by blast
qed

theorem comma_crt_physical_quotient_observations:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and stable: "comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n"
    and related: "(q,r) \<in> comma_crt_physical_refinement summary n"
  defines "R \<equiv> comma_crt_physical_refinement summary n"
  shows "comma_crt_physical_label summary q = comma_crt_physical_label summary r"
    "comma_all_branches_terminate comma_semantic_total_children q \<longleftrightarrow>
      comma_all_branches_terminate comma_semantic_total_children r"
    "map (\<lambda>x. R `` {x}) (comma_semantic_total_children q) =
      map (\<lambda>x. R `` {x}) (comma_semantic_total_children r)"
proof -
  have eq: "equiv {q. comma_boundary_valid q} R"
    unfolding R_def by (rule comma_crt_physical_refinement_equiv[OF checked])
  have ordered: "list_all2 (\<lambda>q r. (q,r) \<in> R)
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
    unfolding R_def by (rule comma_crt_physical_refinement_stable_ordered(2)[OF stable related])
  show "comma_crt_physical_label summary q = comma_crt_physical_label summary r"
    by (rule comma_crt_physical_refinement_label[OF related])
  show "comma_all_branches_terminate comma_semantic_total_children q \<longleftrightarrow>
      comma_all_branches_terminate comma_semantic_total_children r"
    by (rule comma_crt_physical_related_live_dead[OF stable related])
  have "list_all2 (\<lambda>x y. R `` {x} = R `` {y})
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
    using ordered equiv_class_eq[OF eq] by (auto simp: list_all2_conv_all_nth)
  then show "map (\<lambda>x. R `` {x}) (comma_semantic_total_children q) =
      map (\<lambda>x. R `` {x}) (comma_semantic_total_children r)"
    by (auto simp: list_all2_conv_all_nth intro!: nth_equalityI)
qed

text \<open>The source quotient uses the least stable refinement. Its members
are physical-state classes, not historical selector IDs. The termination
component below records all-branch termination; it does not assume that a
historical live bit has already been linked to that property.\<close>

definition comma_crt_source_stable_index where
  "comma_crt_source_stable_index summary =
    (LEAST n. comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n)"

definition comma_crt_source_relation where
  "comma_crt_source_relation summary = comma_crt_physical_refinement summary
    (comma_crt_source_stable_index summary)"

definition comma_crt_source_classes where
  "comma_crt_source_classes summary =
    set comma_boundary_states // comma_crt_source_relation summary"

definition comma_crt_source_class where
  "comma_crt_source_class summary q = comma_crt_source_relation summary `` {q}"

definition comma_crt_source_representative where
  "comma_crt_source_representative C = (SOME q. q \<in> C)"

definition comma_crt_source_class_payload where
  "comma_crt_source_class_payload summary C =
    (let q = comma_crt_source_representative C in
      (comma_crt_physical_label summary q,
       comma_all_branches_terminate comma_semantic_total_children q,
       map (comma_crt_source_class summary) (comma_semantic_total_children q)))"

lemma comma_crt_source_stable_index_correct:
  "comma_crt_physical_refinement summary (Suc (comma_crt_source_stable_index summary)) =
    comma_crt_source_relation summary"
  unfolding comma_crt_source_stable_index_def comma_crt_source_relation_def
  by (rule LeastI_ex[OF comma_crt_physical_refinement_stabilizes])

lemma comma_crt_source_relation_equiv:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
  shows "equiv (set comma_boundary_states) (comma_crt_source_relation summary)"
  unfolding comma_crt_source_relation_def comma_boundary_states_set
  by (rule comma_crt_physical_refinement_equiv[OF checked])

lemma comma_crt_source_classes_finite:
  "finite (comma_crt_source_classes summary)"
  unfolding comma_crt_source_classes_def quotient_def by simp

lemma comma_crt_source_class_registered:
  assumes valid: "comma_boundary_valid q"
  shows "comma_crt_source_class summary q \<in> comma_crt_source_classes summary"
  unfolding comma_crt_source_class_def comma_crt_source_classes_def
  by (rule quotientI) (use valid in \<open>simp add: comma_boundary_states_set\<close>)

lemma comma_crt_source_representative_related:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "(q,comma_crt_source_representative (comma_crt_source_class summary q))
    \<in> comma_crt_source_relation summary"
proof -
  have self: "(q,q) \<in> comma_crt_source_relation summary"
    unfolding comma_crt_source_relation_def
    by (rule comma_crt_physical_refinement_refl[OF checked valid])
  have nonempty: "\<exists>r. r \<in> comma_crt_source_class summary q"
    using self unfolding comma_crt_source_class_def by blast
  have "comma_crt_source_representative (comma_crt_source_class summary q) \<in>
      comma_crt_source_class summary q"
    unfolding comma_crt_source_representative_def by (rule someI_ex[OF nonempty])
  then show ?thesis unfolding comma_crt_source_class_def by blast
qed

theorem comma_crt_source_registered_payload:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "comma_crt_source_class_payload summary (comma_crt_source_class summary q) =
    (comma_crt_physical_label summary q,
     comma_all_branches_terminate comma_semantic_total_children q,
     map (comma_crt_source_class summary) (comma_semantic_total_children q))"
proof -
  have stable: "comma_crt_physical_refinement summary
      (Suc (comma_crt_source_stable_index summary)) =
      comma_crt_physical_refinement summary (comma_crt_source_stable_index summary)"
    using comma_crt_source_stable_index_correct[of summary]
    unfolding comma_crt_source_relation_def .
  have related: "(q,comma_crt_source_representative (comma_crt_source_class summary q))
      \<in> comma_crt_physical_refinement summary (comma_crt_source_stable_index summary)"
    using comma_crt_source_representative_related[OF checked valid]
    unfolding comma_crt_source_relation_def .
  note observations = comma_crt_physical_quotient_observations[OF checked stable related]
  have class_function: "comma_crt_source_class summary =
      (\<lambda>x. comma_crt_physical_refinement summary
        (comma_crt_source_stable_index summary) `` {x})"
    by (rule ext, simp only: comma_crt_source_class_def comma_crt_source_relation_def)
  have children: "map (comma_crt_source_class summary) (comma_semantic_total_children q) =
      map (comma_crt_source_class summary)
        (comma_semantic_total_children
          (comma_crt_source_representative (comma_crt_source_class summary q)))"
    using observations(3)
    by (simp only: class_function)
  show ?thesis
    unfolding comma_crt_source_class_payload_def Let_def
    using observations(1,2) children by simp
qed

lemma comma_crt_source_registered_children:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "set (map (comma_crt_source_class summary) (comma_semantic_total_children q))
    \<subseteq> comma_crt_source_classes summary"
  using comma_crt_registered_ordered_child_sources(1)[OF valid checked]
    comma_crt_source_class_registered by auto

text \<open>The quotient supplies the same two-slot consumer interface used by
ordered future transport. Terminating classes are retained; the Boolean in
the payload records all-branch termination, not a historical live bit.\<close>

definition comma_crt_source_action_lookup where
  "comma_crt_source_action_lookup summary C =
    (if C \<in> comma_crt_source_classes summary
     then Some (comma_crt_source_class_payload summary C) else None)"

definition comma_crt_source_action_children where
  "comma_crt_source_action_children summary C =
    (case snd (snd (comma_crt_source_class_payload summary C)) of
      [north,zero] \<Rightarrow> (Some north,Some zero)
    | _ \<Rightarrow> (None,None))"

theorem comma_crt_source_ordered_action:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "comma_crt_source_action_lookup summary (comma_crt_source_class summary q) =
      Some (comma_crt_physical_label summary q,
        comma_all_branches_terminate comma_semantic_total_children q,
        map (comma_crt_source_class summary) (comma_semantic_total_children q))"
    "map (comma_crt_source_class summary) (comma_semantic_total_children q) =
      comma_future_ordered_children (comma_crt_source_action_children summary)
        (comma_crt_source_class summary q)"
    "\<And>child. child \<in> set (comma_semantic_total_children q) \<Longrightarrow>
      comma_crt_source_class summary child \<in> comma_crt_source_classes summary"
proof -
  note payload = comma_crt_source_registered_payload[OF checked valid]
  have registered: "comma_crt_source_class summary q \<in> comma_crt_source_classes summary"
    by (rule comma_crt_source_class_registered[OF valid])
  show "comma_crt_source_action_lookup summary (comma_crt_source_class summary q) =
      Some (comma_crt_physical_label summary q,
        comma_all_branches_terminate comma_semantic_total_children q,
        map (comma_crt_source_class summary) (comma_semantic_total_children q))"
    using registered payload by (simp add: comma_crt_source_action_lookup_def)
  show "map (comma_crt_source_class summary) (comma_semantic_total_children q) =
      comma_future_ordered_children (comma_crt_source_action_children summary)
        (comma_crt_source_class summary q)"
    using payload
    by (cases "comma_semantic_total_macro q")
      (simp_all add: comma_semantic_total_children_def comma_future_ordered_children_def
        comma_future_edge_def comma_crt_source_action_children_def)
  show "comma_crt_source_class summary child \<in> comma_crt_source_classes summary"
    if "child \<in> set (comma_semantic_total_children q)" for child
    using comma_crt_source_registered_children[OF checked valid] that by auto
qed

text \<open>The older FutureCID observation retains only landmine versus fork
and the fork digit. It does not retain the physical height, which still
controls the phase shift and is kept in the source action.\<close>

fun comma_crt_coarse_control where
  "comma_crt_coarse_control (Comma_Landmine_At delta) = None"
| "comma_crt_coarse_control (Comma_Fork_At digit delta) = Some digit"

fun comma_crt_label_control where
  "comma_crt_label_control None = None"
| "comma_crt_label_control (Some (height,terminal)) =
    Some (comma_crt_coarse_control (comma_summary_outcome height terminal))"

definition comma_crt_source_control_lookup where
  "comma_crt_source_control_lookup summary C =
    map_option (\<lambda>(label,terminated,children).
      (comma_crt_label_control label,terminated,children))
      (comma_crt_source_action_lookup summary C)"

lemma comma_crt_source_label_outcome:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
    and label: "comma_crt_physical_label summary q = Some (height,terminal)"
  shows "comma_semantic_total_macro q = comma_summary_outcome height terminal"
proof -
  obtain kind digit phase where q: "q = (kind,digit,phase)" by (cases q) auto
  have projection: "comma_crt_projected_head_readout summary
      (comma_crt_source_control_reader comma_crt_checked_head_controls)
      (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"
    by (rule comma_crt_source_head_projection[OF valid])
  obtain control where chart: "comma_crt_chart_projection phase
      (comma_summary_chart_control phase (comma_finite_initial q)) = control"
    and readout: "comma_crt_boundary_summary summary (comma_summary_clock_of phase) control =
      Some (height,terminal)"
    using projection label
    unfolding q comma_crt_projected_head_readout_def comma_crt_physical_label_def
      comma_future_reader_output_at_def by auto
  show ?thesis
    by (rule comma_crt_projected_boundary_action(2)[OF valid checked])
      (use chart readout in \<open>simp_all add: q\<close>)
qed

lemma comma_crt_source_label_present:
  assumes valid: "comma_boundary_valid q"
  shows "\<exists>height terminal. comma_crt_physical_label summary q = Some (height,terminal)"
proof -
  obtain kind digit phase where q: "q = (kind,digit,phase)" by (cases q) auto
  let ?event = "comma_summary_chart_control phase (comma_finite_initial q)"
  have shape: "comma_sector_base_admitted ?event"
    using comma_crt_boundary_chart_base_admitted[OF valid] by (simp only: q prod.sel)
  have defined: "comma_decade_summary_resume height terminal phase event \<noteq> None"
    if admitted: "comma_sector_base_admitted event" for height terminal event
  proof (cases event)
    case (Comma_Round_Cross pos)
    then show ?thesis using admitted
      by (cases pos) (auto simp: comma_decade_root_admitted_def Let_def)
  qed (use admitted in auto)
  note resume = defined[OF shape, of "comma_graph_summary_height summary"
    "comma_graph_summary_terminal summary"]
  have link: "map_option (case_prod comma_summary_outcome)
      (comma_crt_boundary_summary summary (comma_summary_clock_of phase)
        (comma_crt_chart_projection phase ?event)) =
      comma_decade_summary_resume (comma_graph_summary_height summary)
        (comma_graph_summary_terminal summary) phase ?event"
    by (rule comma_crt_boundary_summary_resume[OF shape])
  have readout: "comma_crt_boundary_summary summary (comma_summary_clock_of phase)
      (comma_crt_chart_projection phase ?event) \<noteq> None"
    using link resume by auto
  have projection: "comma_crt_projected_head_readout summary
      (comma_crt_source_control_reader comma_crt_checked_head_controls)
      (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"
    by (rule comma_crt_source_head_projection[OF valid])
  show ?thesis using projection readout
    unfolding q comma_crt_projected_head_readout_def comma_crt_physical_label_def
      comma_future_reader_output_at_def
    by (auto split: option.splits prod.splits)
qed

theorem comma_crt_source_coarse_ordered_action:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "comma_crt_source_control_lookup summary (comma_crt_source_class summary q) =
      Some (Some (comma_crt_coarse_control (comma_semantic_total_macro q)),
        comma_all_branches_terminate comma_semantic_total_children q,
        map (comma_crt_source_class summary) (comma_semantic_total_children q))"
    "map (comma_crt_source_class summary) (comma_semantic_total_children q) =
      comma_future_ordered_children (comma_crt_source_action_children summary)
        (comma_crt_source_class summary q)"
proof -
  obtain height terminal where label:
    "comma_crt_physical_label summary q = Some (height,terminal)"
    using comma_crt_source_label_present[OF valid] by blast
  note action = comma_crt_source_ordered_action[OF checked valid]
  note outcome = comma_crt_source_label_outcome[OF checked valid label]
  show "comma_crt_source_control_lookup summary (comma_crt_source_class summary q) =
      Some (Some (comma_crt_coarse_control (comma_semantic_total_macro q)),
        comma_all_branches_terminate comma_semantic_total_children q,
        map (comma_crt_source_class summary) (comma_semantic_total_children q))"
    using action(1) label outcome by (simp add: comma_crt_source_control_lookup_def)
  show "map (comma_crt_source_class summary) (comma_semantic_total_children q) =
      comma_future_ordered_children (comma_crt_source_action_children summary)
        (comma_crt_source_class summary q)"
    by (rule action(2))
qed

text \<open>Termination of the source quotient and of its physical state
are equivalent. This statement does not identify the historical candidate's
numeric ranks or its live bit.\<close>

theorem comma_crt_source_quotient_termination:
  assumes checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and valid: "comma_boundary_valid q"
  shows "comma_all_branches_terminate comma_semantic_total_children q \<longleftrightarrow>
    comma_all_branches_terminate
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_class summary q)"
proof
  assume terminated: "comma_all_branches_terminate comma_semantic_total_children q"
  then show "comma_all_branches_terminate
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_class summary q)" using valid
  proof (induction rule: comma_all_branches_terminate.induct)
    case (terminal q)
    have ordered: "map (comma_crt_source_class summary) (comma_semantic_total_children q) =
        comma_future_ordered_children (comma_crt_source_action_children summary)
          (comma_crt_source_class summary q)"
      by (rule comma_crt_source_ordered_action(2)[OF checked terminal.prems])
    have "comma_future_ordered_children (comma_crt_source_action_children summary)
        (comma_crt_source_class summary q) = []"
      using ordered terminal.hyps by simp
    then show ?case by (rule comma_all_branches_terminate.terminal)
  next
    case (branch q)
    have ordered: "map (comma_crt_source_class summary) (comma_semantic_total_children q) =
        comma_future_ordered_children (comma_crt_source_action_children summary)
          (comma_crt_source_class summary q)"
      by (rule comma_crt_source_ordered_action(2)[OF checked branch.prems])
    have nonempty: "comma_future_ordered_children (comma_crt_source_action_children summary)
        (comma_crt_source_class summary q) \<noteq> []"
    proof
      assume empty: "comma_future_ordered_children (comma_crt_source_action_children summary)
          (comma_crt_source_class summary q) = []"
      have "comma_semantic_total_children q = []"
        by (rule iffD1[OF map_is_Nil_conv trans[OF ordered empty]])
      with branch.hyps(1) show False by contradiction
    qed
    show ?case
    proof (rule comma_all_branches_terminate.branch)
      show "comma_future_ordered_children (comma_crt_source_action_children summary)
          (comma_crt_source_class summary q) \<noteq> []" by (rule nonempty)
    next
      fix C assume "C \<in> set (comma_future_ordered_children
          (comma_crt_source_action_children summary) (comma_crt_source_class summary q))"
      then obtain child where child: "child \<in> set (comma_semantic_total_children q)"
        and C: "C = comma_crt_source_class summary child"
        using ordered[symmetric] by auto
      have child_valid: "comma_boundary_valid child"
        by (rule comma_crt_registered_ordered_child_sources(1)[OF branch.prems checked child])
      show "comma_all_branches_terminate
          (comma_future_ordered_children (comma_crt_source_action_children summary)) C"
        unfolding C by (rule branch.IH[OF child child_valid])
    qed
  qed
next
  assume terminated: "comma_all_branches_terminate
      (comma_future_ordered_children (comma_crt_source_action_children summary))
      (comma_crt_source_class summary q)"
  show "comma_all_branches_terminate comma_semantic_total_children q"
  proof (rule comma_ordered_class_termination[where
      class_of="comma_crt_source_class summary" and admitted=comma_boundary_valid
      and class_children="comma_future_ordered_children (comma_crt_source_action_children summary)",
      OF terminated valid])
    fix r child
    assume admitted: "comma_boundary_valid r"
      and child: "child \<in> set (comma_semantic_total_children r)"
    show "comma_boundary_valid child"
      by (rule comma_crt_registered_ordered_child_sources(1)[OF admitted checked child])
  next
    fix r assume admitted: "comma_boundary_valid r"
    show "map (comma_crt_source_class summary) (comma_semantic_total_children r) =
        comma_future_ordered_children (comma_crt_source_action_children summary)
          (comma_crt_source_class summary r)"
      by (rule comma_crt_source_ordered_action(2)[OF checked admitted])
  qed
qed

ML \<open>
  val checked = @{thms comma_crt_registered_source_indexed_transport
    comma_crt_registered_ordered_child_sources
    comma_crt_physical_refinement_descends comma_crt_physical_refinement_valid
    comma_crt_physical_refinement_label comma_crt_physical_refinement_stable_ordered
    comma_crt_valid_states_finite comma_crt_physical_refinement_finite
    comma_crt_physical_refinement_stabilizes comma_crt_physical_stable_congruence
    comma_crt_physical_refinement_symmetric comma_crt_physical_related_child
    comma_crt_physical_related_termination comma_crt_physical_related_live_dead
    comma_crt_physical_refinement_refl comma_crt_physical_refinement_trans
    comma_crt_physical_refinement_equiv comma_crt_physical_quotient_observations
    comma_crt_source_stable_index_correct comma_crt_source_relation_equiv
    comma_crt_source_classes_finite comma_crt_source_class_registered
    comma_crt_source_representative_related comma_crt_source_registered_payload
    comma_crt_source_registered_children comma_crt_source_ordered_action
    comma_crt_source_label_outcome comma_crt_source_label_present
    comma_crt_source_coarse_ordered_action
    comma_crt_source_quotient_termination};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "registered source to indexed future" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted registered indexed source bridge";
\<close>

end
