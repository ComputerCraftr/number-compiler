theory Comma_Symbolic_Future_Export_Binding
  imports Comma_Symbolic_Future_Export_Encoding.Comma_Symbolic_Future_Export_Encoding
    Comma_Symbolic_Future_Phase_Masks.Comma_Symbolic_Future_Phase_Masks
    Comma_Symbolic_Boundary_Actions.Comma_Symbolic_Boundary_Actions
    Comma_Symbolic_Future_Controls.Comma_Symbolic_Future_Controls
begin

definition comma_m204_export_graph_checked :: "comma_decade_terminal list \<Rightarrow> bool" where
  "comma_m204_export_graph_checked controls \<longleftrightarrow>
    length controls = 4716 \<and>
    comma_crt_mdd_table_wellformed [3,4,7,11] comma_m204_candidate_nodes \<and>
    comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots \<and>
    (\<forall>cid<4716. \<exists>q. comma_boundary_valid q \<and>
      comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some cid) \<and>
    (\<forall>q. comma_boundary_valid q \<longrightarrow>
      comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action 5 q) \<and>
      (\<exists>cid n terminal. cid < 4716 \<and> n < 33 \<and>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some cid \<and>
        comma_symbolic_boundary_action 5 q = Comma_Guarded_Stop n terminal \<and>
        controls ! cid = terminal))"

theorem comma_m204_export_graph_from_phase_masks:
  assumes controls: "length controls = 4716"
    and wellformed: "comma_crt_mdd_table_wellformed [3,4,7,11] comma_m204_candidate_nodes"
    and graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and reached: "\<And>cid. cid < 4716 \<Longrightarrow> \<exists>q. comma_boundary_valid q \<and>
      comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some cid"
    and cert: "comma_m204_phase_control_certificate support outcome (\<lambda>cid. controls ! cid)"
    and support: "\<And>kind a cid p. p < 924 \<Longrightarrow>
      p \<in> support kind a cid \<longleftrightarrow>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    and outcome: "\<And>kind a action p. p < 924 \<Longrightarrow>
      p \<in> outcome kind a action \<longleftrightarrow> comma_symbolic_boundary_action 5 (kind,a,p) = action"
    and stop: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      \<exists>n<33. \<exists>terminal. comma_symbolic_boundary_action 5 q = Comma_Guarded_Stop n terminal"
  shows "comma_m204_export_graph_checked controls"
proof -
  have shape: "comma_m204_phase_mask_certificate support outcome"
    by (rule comma_m204_phase_control_base[OF cert])
  have checked: "comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action 5 q) \<and>
      (\<exists>cid n terminal. cid < 4716 \<and> n < 33 \<and>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some cid \<and>
        comma_symbolic_boundary_action 5 q = Comma_Guarded_Stop n terminal \<and>
        controls ! cid = terminal)"
    if valid: "comma_boundary_valid q" for q
  proof -
    obtain kind a p where state: "q = (kind,a,p)" by (cases q) auto
    have digit: "2 \<le> a" "a \<le> 9" and phase: "p < 924"
      using valid by (simp_all add: state comma_boundary_valid_def)
    obtain cid where cid: "cid < 4716"
      and lookup: "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
      using comma_m204_class_total_on_boundary[OF digit] by blast
    obtain n terminal where n: "n < 33"
      and terminal: "comma_symbolic_boundary_action 5 (kind,a,p) = Comma_Guarded_Stop n terminal"
      using stop[OF valid] state by auto
    note slots = comma_m204_phase_mask_terminal_check[OF shape support outcome digit phase]
    note control = comma_m204_phase_control_exact[OF cert support outcome digit cid phase n lookup terminal]
    show ?thesis using slots cid n lookup terminal control unfolding state by blast
  qed
  show ?thesis unfolding comma_m204_export_graph_checked_def
    using controls wellformed graph reached checked by blast
qed

ML \<open>
  val checked = @{thms comma_m204_export_graph_from_phase_masks};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Symbolic Future publication contract" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Symbolic Future publication contract"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

ML_file "rankfree_graph_binding.ML"

end
