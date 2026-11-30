theory Comma_Symbolic_Conditional_Release
  imports Comma_Symbolic_Boundary_Future_Writer.Comma_Symbolic_Boundary_Future_Writer
    Comma_Symbolic_Future_Export_Binding.Comma_Symbolic_Future_Export_Binding
    Comma_Symbolic_Source20_Writer.Comma_Symbolic_Source20_Writer
begin

text \<open>This assembly is conditional. The candidate graph/source closure and
finite exponent-five entry filter remain explicit premises; it neither exports
an artifact nor registers a production release.\<close>

theorem comma_symbolic_conditional_release:
  fixes left right :: "nat \<Rightarrow> nat" and root :: nat
  assumes checked_graph: "comma_m204_export_graph_checked comma_m204_candidate_controls"
    and entries: "\<And>x. x \<le> 90 \<Longrightarrow> comma_literal_unbounded (100000+x) \<Longrightarrow>
      x = 3 \<or> x = 34 \<or> x = 75"
  shows "comma_literal_unbounded 19999999999"
    and "\<not> comma_literal_unbounded 20000000000"
    and "root \<in> comma_decimal_roots \<Longrightarrow> (comma_literal_unbounded root \<longleftrightarrow> root = 20)"
    and "\<lbrakk>left 0 = 20; right 0 = 20; \<And>j. comma_child (left j) (left (Suc j));
      \<And>j. comma_child (right j) (right (Suc j)); i \<le> 412987858\<rbrakk> \<Longrightarrow> left i = right i"
    and "\<lbrakk>left 0 = 20; right 0 = 20; \<And>j. comma_child (left j) (left (Suc j));
      \<And>j. comma_child (right j) (right (Suc j))\<rbrakk> \<Longrightarrow>
      comma_symbolic_future_writer.comma_symbolic_future_nth
      (set comma_m204_graph_live) comma_m204_graph_slots
      (comma_m204_boundary_class \<circ> fst) (comma_boundary_position_slots 5)
      (\<lambda>s. comma_writer_duration (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s))
      (\<lambda>s. comma_writer_point (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s))
      ((Comma_N,2,10),10) n = left (412987859+n)"
proof -
  have graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    using checked_graph by (simp add: comma_m204_export_graph_checked_def)
  have checked: "comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action 5 q)"
    if "comma_boundary_valid q" for q
  proof -
    obtain kind digit phase where coordinates: "q = (kind,digit,phase)"
      by (cases q) auto
    show ?thesis using checked_graph that
      by (auto simp: coordinates comma_m204_export_graph_checked_def)
  qed
  interpret writer: comma_symbolic_future_writer "{0..<4716}" "set comma_m204_graph_live" comma_m204_graph_slots
    comma_boundary_position_admitted "comma_m204_boundary_class \<circ> fst" "comma_boundary_position_slots 5"
    comma_boundary_writer_physical
    "\<lambda>s. comma_writer_duration (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s)"
    "comma_boundary_writer_endpoint 5"
    "\<lambda>s. comma_writer_point (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s)"
    by (rule comma_m204_boundary_future_writer[OF graph checked])
  have north_admitted: "comma_boundary_position_admitted ((Comma_N,2,10),10)"
    by (simp add: comma_boundary_position_admitted_def comma_boundary_valid_def)
  have north_live: "(comma_m204_boundary_class \<circ> fst) ((Comma_N,2,10),10) \<in> set comma_m204_graph_live"
    using comma_m204_source20_child_classes by (simp add: comma_m204_boundary_class_def)
  have north_value: "comma_boundary_writer_physical ((Comma_N,2,10),10) = 19999999999"
    by (simp add: comma_boundary_value_def)
  have north: "comma_literal_unbounded 19999999999"
    by (rule comma_source20_children_symbolic_liveness(1)[OF graph checked])
  have zero: "\<not> comma_literal_unbounded 20000000000"
    by (rule comma_source20_children_symbolic_liveness(2)[OF graph checked])
  show "comma_literal_unbounded 19999999999" by (rule north)
  show "\<not> comma_literal_unbounded 20000000000" by (rule zero)
  have genuine_entries: "x = 3 \<or> x = 34 \<or> x = 75"
    if "x \<le> 90" "x < 10*((x+9) mod 10)+1" "comma_literal_unbounded (100000+x)" for x
    by (rule entries[OF that(1,3)])
  show "comma_literal_unbounded root \<longleftrightarrow> root = 20" if "root \<in> comma_decimal_roots"
    by (rule comma_symbolic_global_root_from_first_entries[OF that genuine_entries north])
  show "left i = right i" if left_initial: "left 0 = 20" and right_initial: "right 0 = 20"
    and left_edges: "\<And>j. comma_child (left j) (left (Suc j))"
    and right_edges: "\<And>j. comma_child (right j) (right (Suc j))" and bound: "i \<le> 412987858"
    by (rule writer.comma_source20_writer_integration(1)
      [OF north_admitted north_live north_value zero left_initial right_initial left_edges right_edges bound])
  show "comma_symbolic_future_writer.comma_symbolic_future_nth
      (set comma_m204_graph_live) comma_m204_graph_slots
      (comma_m204_boundary_class \<circ> fst) (comma_boundary_position_slots 5)
      (\<lambda>s. comma_writer_duration (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s))
      (\<lambda>s. comma_writer_point (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s))
      ((Comma_N,2,10),10) n = left (412987859+n)"
    if left_initial: "left 0 = 20" and right_initial: "right 0 = 20"
    and left_edges: "\<And>j. comma_child (left j) (left (Suc j))"
    and right_edges: "\<And>j. comma_child (right j) (right (Suc j))"
    by (rule writer.comma_source20_writer_integration(2)
      [OF north_admitted north_live north_value zero left_initial right_initial left_edges right_edges])
qed

theorem comma_symbolic_conditional_source20_unique_stream:
  assumes checked_graph: "comma_m204_export_graph_checked comma_m204_candidate_controls"
    and entries: "\<And>x. x \<le> 90 \<Longrightarrow> comma_literal_unbounded (100000+x) \<Longrightarrow>
      x = 3 \<or> x = 34 \<or> x = 75"
  shows "\<exists>!stream :: nat \<Rightarrow> nat. stream 0 = 20 \<and>
    (\<forall>j. comma_child (stream j) (stream (Suc j)))"
proof -
  have north: "comma_literal_unbounded 19999999999"
    by (rule comma_symbolic_conditional_release(1)[OF checked_graph entries])
  have source: "comma_literal_unbounded 20"
    by (rule comma_literal_unbounded_prefix[OF comma_source20_symbolic_north_literal_path north])
  obtain witness :: "nat \<Rightarrow> nat" where witness_initial: "witness 0 = 20"
    and witness_edges: "\<And>j. comma_child (witness j) (witness (Suc j))"
    using comma_literal_unbounded_infinite_path[OF source] by blast
  show ?thesis
  proof (rule ex1I[of _ witness])
    show "witness 0 = 20 \<and> (\<forall>j. comma_child (witness j) (witness (Suc j)))"
      using witness_initial witness_edges by blast
  next
    fix candidate :: "nat \<Rightarrow> nat"
    assume valid: "candidate 0 = 20 \<and> (\<forall>j. comma_child (candidate j) (candidate (Suc j)))"
    have initial: "candidate 0 = 20" using valid by blast
    have edges: "comma_child (candidate j) (candidate (Suc j))" for j using valid by blast
    show "candidate = witness"
    proof (rule ext)
      fix i
      show "candidate i = witness i"
      proof (cases "i \<le> 412987858")
        case True
        show ?thesis by (rule comma_symbolic_conditional_release(4)
          [OF checked_graph entries initial witness_initial edges witness_edges True])
      next
        case False
        let ?j = "i - 412987859"
        have split: "412987859 + ?j = i" using False by arith
        let ?nth = "comma_symbolic_future_writer.comma_symbolic_future_nth
          (set comma_m204_graph_live) comma_m204_graph_slots
          (comma_m204_boundary_class \<circ> fst) (comma_boundary_position_slots 5)
          (\<lambda>s. comma_writer_duration (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s))
          (\<lambda>s. comma_writer_point (comma_boundary_fixed_writer 5) (comma_boundary_writer_state s))
          ((Comma_N,2,10),10)"
        have candidate_nth: "?nth ?j = candidate (412987859+?j)"
          by (rule comma_symbolic_conditional_release(5)
            [OF checked_graph entries initial witness_initial edges witness_edges])
        have witness_nth: "?nth ?j = witness (412987859+?j)"
          by (rule comma_symbolic_conditional_release(5)
            [OF checked_graph entries witness_initial initial witness_edges edges])
        show ?thesis using candidate_nth witness_nth split by simp
      qed
    qed
  qed
qed

theorem comma_symbolic_conditional_positive_source_lower_bound:
  assumes graph: "comma_m204_export_graph_checked comma_m204_candidate_controls"
    and entries: "\<And>x. x \<le> 90 \<Longrightarrow> comma_literal_unbounded (100000+x) \<Longrightarrow>
      x = 3 \<or> x = 34 \<or> x = 75"
    and positive: "0 < source"
    and infinite: "comma_literal_unbounded source"
  shows "20 \<le> source"
proof -
  obtain root :: nat where decimal: "root \<in> comma_decimal_roots"
    and reach: "rtranclp comma_child root source"
    using comma_every_positive_has_decimal_root[OF positive] by blast
  have prefixes: "\<exists>n. comma_literal_path n root source"
    using reach
  proof (induction rule: rtranclp_induct)
    case base
    show ?case by (rule exI[of _ 0], rule comma_literal_path.zero)
  next
    case (step middle endpoint)
    then obtain n where prefix: "comma_literal_path n root middle" by blast
    show ?case by (rule exI[of _ "Suc n"], rule comma_literal_path_snoc[OF prefix step.hyps(2)])
  qed
  then obtain n where prefix: "comma_literal_path n root source" by blast
  have live_root: "comma_literal_unbounded root"
    by (rule comma_literal_unbounded_prefix[OF prefix infinite])
  have root: "root = 20"
    by (rule iffD1[OF comma_symbolic_conditional_release(3)
      [where root=root, OF graph entries decimal] live_root])
  have bound: "root \<le> source" using reach
  proof (induction rule: rtranclp_induct)
    case base
    show ?case by (rule order_refl)
  next
    case (step middle endpoint)
    have growth: "middle \<le> endpoint"
      by (rule less_imp_le[OF comma_child_strict_growth[OF step.hyps(2)]])
    show ?case by (rule le_trans[OF step.IH growth])
  qed
  show ?thesis using bound by (simp only: root)
qed

ML \<open>
  val checked = @{thms comma_symbolic_conditional_release comma_symbolic_conditional_source20_unique_stream
    comma_symbolic_conditional_positive_source_lower_bound};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Conditional symbolic release" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Conditional symbolic release"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
