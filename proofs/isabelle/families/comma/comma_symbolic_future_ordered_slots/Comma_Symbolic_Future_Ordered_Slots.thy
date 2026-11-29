theory Comma_Symbolic_Future_Ordered_Slots
  imports Comma_Symbolic_Source_Terminal_Class.Comma_Symbolic_Source_Terminal_Class
    Comma_Symbolic_Future_Class_Total.Comma_M204_Class_Total
    Comma_Symbolic_Future_Candidate_Rows.Comma_M204_Candidate_Rows
    Comma_Symbolic_Future_Graph.Comma_Symbolic_Future_Source_Lift
begin

text \<open>The checked terminal phase determines the ordered boundary slots.
When the native source issuer proves the terminal check for each admitted
source, the same check supplies the locale's exact source-edge projection.\<close>

fun comma_symbolic_boundary_slots ::
    "comma_boundary_state \<Rightarrow> comma_guarded_decade \<Rightarrow>
      comma_boundary_state option \<times> comma_boundary_state option" where
  "comma_symbolic_boundary_slots q (Comma_Guarded_Stop n (Comma_Terminal_Fork a)) =
    (Some (Comma_N,a,(snd (snd q)+n) mod 924), Some (Comma_Z,a,(snd (snd q)+n) mod 924))"
| "comma_symbolic_boundary_slots _ _ = (None,None)"

definition comma_m204_boundary_class :: "comma_boundary_state \<Rightarrow> nat" where
  "comma_m204_boundary_class q =
    the (comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q)"

lemma comma_m204_boundary_class_bounded:
  assumes "comma_boundary_valid q"
  shows "comma_m204_boundary_class q \<in> {0..<4716}"
proof -
  obtain kind a r where q: "q = (kind,a,r)" by (cases q) auto
  have a: "2 \<le> a" "a \<le> 9"
    using assms by (simp_all add: q comma_boundary_valid_def)
  obtain cid where bound: "cid < 4716" and lookup:
    "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some cid"
    using comma_m204_class_total_on_boundary[OF a, of kind r] q by blast
  show ?thesis using lookup bound by (simp add: comma_m204_boundary_class_def)
qed

theorem comma_m204_terminal_check_ordered_slots:
  assumes checked: "comma_m204_source_terminal_class_check q action"
  shows "map_option comma_m204_boundary_class (fst (comma_symbolic_boundary_slots q action)) =
      fst (comma_m204_graph_slots (comma_m204_boundary_class q))"
    and "map_option comma_m204_boundary_class (snd (comma_symbolic_boundary_slots q action)) =
      snd (comma_m204_graph_slots (comma_m204_boundary_class q))"
proof -
  note terminal = comma_m204_source_terminal_class_check_exact[OF checked]
  have both: "map_prod (map_option comma_m204_boundary_class) (map_option comma_m204_boundary_class)
        (comma_symbolic_boundary_slots q action) = comma_m204_graph_slots (comma_m204_boundary_class q)"
  proof (cases "comma_m204_source_fork_class_check q action")
    case True
    obtain n a source north zero where "comma_boundary_valid q"
      and action: "action = Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
      and source: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some source"
      and north: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_N,a,(snd (snd q)+n) mod 924) = Some north"
      and zero: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_Z,a,(snd (snd q)+n) mod 924) = Some zero"
      and row: "comma_m204_graph_children source = [north,zero]"
      by (rule comma_m204_source_fork_class_check_exact[OF True])
    show ?thesis using action source north zero row
      by (simp add: comma_m204_boundary_class_def comma_m204_graph_slots_def)
  next
    case False
    obtain n source where action: "action = Comma_Guarded_Stop n Comma_Terminal_Landmine"
      and source: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some source"
      and row: "comma_m204_graph_children source = []"
      using terminal False by blast
    show ?thesis using action source row
      by (simp add: comma_m204_boundary_class_def comma_m204_graph_slots_def)
  qed
  show "map_option comma_m204_boundary_class (fst (comma_symbolic_boundary_slots q action)) =
      fst (comma_m204_graph_slots (comma_m204_boundary_class q))"
    using arg_cong[where f=fst, OF both] by (simp only: fst_map_prod)
  show "map_option comma_m204_boundary_class (snd (comma_symbolic_boundary_slots q action)) =
      snd (comma_m204_graph_slots (comma_m204_boundary_class q))"
    using arg_cong[where f=snd, OF both] by (simp only: snd_map_prod)
qed

theorem comma_m204_terminal_check_child_admitted:
  assumes checked: "comma_m204_source_terminal_class_check q action"
    and edge: "comma_future_edge (\<lambda>q. comma_symbolic_boundary_slots q action) q slot = Some child"
  shows "comma_boundary_valid child"
proof -
  note terminal = comma_m204_source_terminal_class_check_exact[OF checked]
  show ?thesis
  proof (cases "comma_m204_source_fork_class_check q action")
    case True
    obtain n a source north zero where "comma_boundary_valid q"
      and action: "action = Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
      and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some source"
      and north: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_N,a,(snd (snd q)+n) mod 924) = Some north"
      and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_Z,a,(snd (snd q)+n) mod 924) = Some zero"
      and "comma_m204_graph_children source = [north,zero]"
      by (rule comma_m204_source_fork_class_check_exact[OF True])
    have digit: "2 \<le> a" "a \<le> 9" using north
      by (auto simp: comma_symbolic_future_class_def split: if_splits)
    show ?thesis using edge action digit
      by (auto simp: comma_future_edge_def comma_boundary_valid_def split: if_splits)
  next
    case False
    then obtain n where "action = Comma_Guarded_Stop n Comma_Terminal_Landmine"
      using terminal by blast
    then show ?thesis using edge by (auto simp: comma_future_edge_def split: if_splits)
  qed
qed

theorem comma_m204_checked_source_locale:
  assumes graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and checked: "\<And>q. comma_boundary_valid q \<Longrightarrow> comma_m204_source_terminal_class_check q (stop q)"
  shows "comma_symbolic_future_source {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots
    comma_boundary_valid comma_m204_boundary_class (\<lambda>q. comma_symbolic_boundary_slots q (stop q))"
proof (rule comma_symbolic_future_source.intro[OF graph], unfold_locales)
  fix q
  assume valid: "comma_boundary_valid q"
  show "comma_m204_boundary_class q \<in> {0..<4716}"
    by (rule comma_m204_boundary_class_bounded[OF valid])
next
  fix q slot child
  assume valid: "comma_boundary_valid q"
    and edge: "comma_future_edge (\<lambda>q. comma_symbolic_boundary_slots q (stop q)) q slot = Some child"
  have fixed: "comma_future_edge (\<lambda>r. comma_symbolic_boundary_slots r (stop q)) q slot = Some child"
    using edge by (simp only: comma_future_edge_def)
  show "comma_boundary_valid child"
    by (rule comma_m204_terminal_check_child_admitted[OF checked[OF valid] fixed])
next
  fix q :: comma_boundary_state and slot :: nat
  assume valid: "comma_boundary_valid q" and bound: "slot < 2"
  have slots: "slot = 0 \<or> slot = 1" using bound by arith
  show "map_option comma_m204_boundary_class
      (comma_future_edge (\<lambda>q. comma_symbolic_boundary_slots q (stop q)) q slot) =
    comma_future_edge comma_m204_graph_slots (comma_m204_boundary_class q) slot"
    using slots comma_m204_terminal_check_ordered_slots[OF checked[OF valid]]
    by (auto simp: comma_future_edge_def)
qed

ML \<open>
  val checked = @{thms comma_m204_boundary_class_bounded comma_m204_terminal_check_ordered_slots
    comma_m204_terminal_check_child_admitted comma_m204_checked_source_locale};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Checked terminal projection into M204 ordered slots" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Checked source slots"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
