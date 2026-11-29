theory Comma_Symbolic_Future_Sparse_Pairs
  imports Comma_Symbolic_Future_Export_Binding.Comma_Symbolic_Future_Export_Binding
begin

unbundle bit_operations_syntax

definition comma_m204_sparse_mask :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_m204_sparse_mask entries cid =
    (case map_of entries cid of None \<Rightarrow> 0 | Some guard \<Rightarrow> guard)"

definition comma_m204_sparse_pair_ok ::
  "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list) \<Rightarrow>
    (nat \<Rightarrow> comma_decade_terminal) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> comma_guarded_decade) \<Rightarrow> bool" where
  "comma_m204_sparse_pair_ok masks control cid source cell \<longleftrightarrow>
    (case cell of (guard,action) \<Rightarrow>
      let shared = source AND guard in shared = 0 \<or>
      (case action of Comma_Guarded_Stop n terminal \<Rightarrow>
        control cid = terminal \<and>
        (case terminal of
          Comma_Terminal_Landmine \<Rightarrow> comma_m204_graph_children cid = []
        | Comma_Terminal_Fork b \<Rightarrow>
            2 \<le> b \<and> b \<le> 9 \<and>
            (\<exists>north zero. comma_m204_graph_children cid = [north,zero] \<and>
              shared AND comma_rotate_phase n (comma_m204_sparse_mask (masks Comma_N b) north) = shared \<and>
              shared AND comma_rotate_phase n (comma_m204_sparse_mask (masks Comma_Z b) zero) = shared))
      | _ \<Rightarrow> False))"

primrec comma_m204_union_guards :: "(nat \<times> comma_guarded_decade) list \<Rightarrow> nat" where
  "comma_m204_union_guards [] = 0"
| "comma_m204_union_guards (cell # cells) = fst cell OR comma_m204_union_guards cells"

lemma comma_m204_union_guards_bit:
  "bit (comma_m204_union_guards cells) phase \<longleftrightarrow>
    (\<exists>cell\<in>set cells. bit (fst cell) phase)"
proof (induction cells)
  case Nil
  show ?case by (simp add: bit_iff_odd)
next
  case (Cons cell cells)
  have "bit (comma_m204_union_guards (cell#cells)) phase =
      (bit (fst cell) phase \<or> bit (comma_m204_union_guards cells) phase)"
    by (simp only: comma_m204_union_guards.simps bit_or_iff)
  also have "\<dots> = (\<exists>item\<in>set (cell#cells). bit (fst item) phase)"
    by (simp add: Cons.IH)
  finally show ?case .
qed

definition comma_m204_selected_outcomes_ok ::
  "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list) \<Rightarrow>
    (nat \<Rightarrow> comma_decade_terminal) \<Rightarrow>
    (nat \<times> comma_guarded_decade) list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> (nat \<times> comma_guarded_decade) list \<Rightarrow> bool" where
  "comma_m204_selected_outcomes_ok masks control rows cid source selected \<longleftrightarrow>
    set selected \<subseteq> set rows \<and>
    source AND comma_m204_union_guards selected = source \<and>
    list_all (comma_m204_sparse_pair_ok masks control cid source) selected"

text \<open>For each literal class guard, the issuer selects actual outcome
cells whose union covers that guard. An omitted outcome cannot change a
result because exactly one typed outcome has the queried phase. The coverage
receipt avoids checking every disjoint class and outcome pair.\<close>

lemma comma_m204_selected_outcomes_okI:
  assumes "list_all (\<lambda>cell. cell \<in> set rows) selected"
    and "source AND comma_m204_union_guards selected = source"
    and "list_all (comma_m204_sparse_pair_ok masks control cid source) selected"
  shows "comma_m204_selected_outcomes_ok masks control rows cid source selected"
  using assms by (simp add: comma_m204_selected_outcomes_ok_def list_all_iff subset_iff)

lemma comma_m204_sparse_mask_selected:
  assumes bit: "bit (comma_m204_sparse_mask entries cid) phase"
  obtains mask where "(cid,mask) \<in> set entries" "bit mask phase"
proof (cases "map_of entries cid")
  case None
  with bit show thesis by (simp add: comma_m204_sparse_mask_def bit_iff_odd)
next
  case (Some mask)
  have entry: "(cid,mask) \<in> set entries" by (rule map_of_SomeD[OF Some])
  have active: "bit mask phase" using bit Some by (simp add: comma_m204_sparse_mask_def)
  show thesis by (rule that[OF entry active])
qed

lemma comma_m204_sparse_pair_shift:
  fixes source target :: nat
  assumes phase: "phase < 924" and source: "bit source phase"
    and checked: "source AND comma_rotate_phase n target = source"
  shows "bit target ((phase+n) mod 924)"
proof -
  have "bit (source AND comma_rotate_phase n target) phase"
    using source by (simp only: checked)
  then show ?thesis by (simp add: bit_and_iff comma_guard_rotate_phase_bit phase)
qed

theorem comma_m204_export_graph_from_sparse_pairs:
  fixes masks :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list"
    and rows :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> comma_guarded_decade) list"
    and controls :: "comma_decade_terminal list"
  assumes controls: "length controls = 4716"
    and wellformed: "comma_crt_mdd_table_wellformed [3,4,7,11] comma_m204_candidate_nodes"
    and graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and reached: "\<And>cid. cid < 4716 \<Longrightarrow> \<exists>q. comma_boundary_valid q \<and>
      comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some cid"
    and source: "\<And>kind a cid phase. 2 \<le> a \<Longrightarrow> a \<le> 9 \<Longrightarrow> phase < 924 \<Longrightarrow>
      bit (comma_m204_sparse_mask (masks kind a) cid) phase \<longleftrightarrow>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,phase) = Some cid"
    and rows: "\<And>kind a. 2 \<le> a \<Longrightarrow> a \<le> 9 \<Longrightarrow>
      comma_guarded_rows_exact (rows kind a) (\<lambda>p. comma_symbolic_boundary_action 5 (kind,a,p))"
    and stop: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      \<exists>n<33. \<exists>terminal. comma_symbolic_boundary_action 5 q = Comma_Guarded_Stop n terminal"
    and checked: "\<And>kind a. 2 \<le> a \<Longrightarrow> a \<le> 9 \<Longrightarrow>
      list_all (\<lambda>(cid,guard). \<exists>selected.
        comma_m204_selected_outcomes_ok masks (\<lambda>i. controls ! i) (rows kind a) cid guard selected)
        (masks kind a)"
  shows "comma_m204_export_graph_checked controls"
proof -
  have all: "comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action 5 q) \<and>
      (\<exists>cid n terminal. cid < 4716 \<and> n < 33 \<and>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some cid \<and>
        comma_symbolic_boundary_action 5 q = Comma_Guarded_Stop n terminal \<and>
        controls ! cid = terminal)"
    if valid: "comma_boundary_valid q" for q
  proof -
    obtain kind a phase where q: "q = (kind,a,phase)" by (cases q) auto
    have digit: "2 \<le> a" "a \<le> 9" and phase: "phase < 924"
      using valid by (simp_all add: q comma_boundary_valid_def)
    obtain cid where cid: "cid < 4716" and class_present:
      "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,phase) = Some cid"
      using comma_m204_class_total_on_boundary[OF digit] by blast
    obtain n terminal where n: "n < 33" and action:
      "comma_symbolic_boundary_action 5 (kind,a,phase) = Comma_Guarded_Stop n terminal"
      using stop[OF valid] q by auto
    have present: "bit (comma_m204_sparse_mask (masks kind a) cid) phase"
      using source[where kind=kind and cid=cid, OF digit phase] class_present by blast
    obtain base where base: "(cid,base) \<in> set (masks kind a)" "bit base phase"
      by (rule comma_m204_sparse_mask_selected[OF present])
    note class_checks = checked[where kind=kind, OF digit, unfolded list_all_iff]
    obtain selected where selection:
      "comma_m204_selected_outcomes_ok masks (\<lambda>i. controls ! i) (rows kind a) cid base selected"
      using bspec[OF class_checks base(1)] by auto
    from selection have admitted: "set selected \<subseteq> set (rows kind a)"
      and coverage: "base AND comma_m204_union_guards selected = base"
      and pairs: "\<forall>x\<in>set selected. comma_m204_sparse_pair_ok masks (\<lambda>i. controls ! i) cid base x"
      by (simp_all add: comma_m204_selected_outcomes_ok_def list_all_iff)
    have "bit (base AND comma_m204_union_guards selected) phase"
      using base(2) by (simp only: coverage)
    then have union: "bit (comma_m204_union_guards selected) phase" by (simp add: bit_and_iff)
    then obtain guard out where cell: "(guard,out) \<in> set selected" "bit guard phase"
      unfolding comma_m204_union_guards_bit by (auto split: prod.splits)
    have actual: "(guard,out) \<in> set (rows kind a)" by (rule subsetD[OF admitted cell(1)])
    have out: "out = Comma_Guarded_Stop n terminal"
    proof -
      have exact: "\<forall>phase<924. \<forall>out.
        (\<exists>g. (g,out) \<in> set (rows kind a) \<and> bit g phase) =
          (out = comma_symbolic_boundary_action 5 (kind,a,phase))"
        using rows[where kind=kind, OF digit] unfolding comma_guarded_rows_exact_def .
      have at_phase: "\<forall>out. (\<exists>g. (g,out) \<in> set (rows kind a) \<and> bit g phase) =
          (out = comma_symbolic_boundary_action 5 (kind,a,phase))"
        by (rule mp[OF spec[OF exact] phase])
      have at_out: "(\<exists>g. (g,out) \<in> set (rows kind a) \<and> bit g phase) =
          (out = comma_symbolic_boundary_action 5 (kind,a,phase))"
        by (rule spec[OF at_phase])
      have witness: "\<exists>g. (g,out) \<in> set (rows kind a) \<and> bit g phase"
        by (rule exI[where x=guard], rule conjI[OF actual cell(2)])
      have "out = comma_symbolic_boundary_action 5 (kind,a,phase)"
        by (rule iffD1[OF at_out witness])
      then show ?thesis by (simp only: action)
    qed
    note pair = bspec[OF pairs cell(1), unfolded out]
    have active: "bit (base AND guard) phase" using base(2) cell(2) by (simp add: bit_and_iff)
    have nonzero: "base AND guard \<noteq> 0"
    proof
      assume zero: "base AND guard = 0"
      from active show False by (simp add: zero bit_iff_odd_drop_bit)
    qed
    have control: "controls ! cid = terminal"
      using pair nonzero by (simp add: comma_m204_sparse_pair_ok_def Let_def)
    have slots: "comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action 5 q)"
    proof (cases terminal)
      case Comma_Terminal_Landmine
      have slots: "comma_m204_graph_children cid = []"
        using pair nonzero by (simp add: comma_m204_sparse_pair_ok_def Let_def Comma_Terminal_Landmine)
      show ?thesis using class_present slots valid action
        by (simp add: q Comma_Terminal_Landmine comma_m204_source_terminal_class_check_def)
    next
      case (Comma_Terminal_Fork b)
      obtain north zero where next_digit: "2 \<le> b" "b \<le> 9"
        and children: "comma_m204_graph_children cid = [north,zero]"
        and north_check: "(base AND guard) AND comma_rotate_phase n
          (comma_m204_sparse_mask (masks Comma_N b) north) = base AND guard"
        and zero_check: "(base AND guard) AND comma_rotate_phase n
          (comma_m204_sparse_mask (masks Comma_Z b) zero) = base AND guard"
        using pair nonzero by (auto simp: comma_m204_sparse_pair_ok_def Let_def Comma_Terminal_Fork)
      have next_phase: "(phase+n) mod 924 < 924" by simp
      have north: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_N,b,(phase+n) mod 924) = Some north"
        using source[where kind=Comma_N and cid=north, OF next_digit next_phase]
          comma_m204_sparse_pair_shift[OF phase active north_check] by blast
      have zero: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_Z,b,(phase+n) mod 924) = Some zero"
        using source[where kind=Comma_Z and cid=zero, OF next_digit next_phase]
          comma_m204_sparse_pair_shift[OF phase active zero_check] by blast
      show ?thesis using valid class_present children north zero action
        by (simp add: q Comma_Terminal_Fork comma_m204_source_terminal_class_check_def
          comma_m204_source_fork_class_check_def)
    qed
    show ?thesis using cid n class_present action control slots unfolding q by blast
  qed
  show ?thesis unfolding comma_m204_export_graph_checked_def
    using controls wellformed graph reached all by blast
qed

ML \<open>
  val checked = @{thms comma_m204_sparse_mask_selected comma_m204_sparse_pair_shift
    comma_m204_export_graph_from_sparse_pairs};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Sparse Future class and source row intersections" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Sparse Future class and source row intersections"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

ML_file "selected_outcomes.ML"

end
