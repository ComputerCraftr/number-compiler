theory Comma_Symbolic_Future_Weighted_Bridge
  imports Comma_Symbolic_Future_Writer_Bridge.Comma_Symbolic_Future_Writer_Bridge
    Comma_Source_Action_Writer_Bridge.Comma_Source_Round_Writer
begin

text \<open>A checked weighted writer supplies its own exact physical cut. A
separate authenticated Future source supplies the live ordered edge; these
assumptions remain explicit until a concrete source and graph are proved.\<close>

context comma_symbolic_future_source
begin

theorem selected_weighted_writer_cut:
  fixes writer_value :: "'s \<Rightarrow> nat" and writer_admitted :: "'s \<Rightarrow> bool"
    and action :: "'s comma_symbolic_writer_action" and child_value :: "'b \<Rightarrow> nat"
  assumes checked: "comma_symbolic_writer_action_sound writer_value writer_admitted action"
    and writer_source: "writer_admitted state"
    and bound: "j \<le> comma_writer_duration action state"
    and source: "admitted q" and current_live: "class_of q \<in> live"
    and ordered: "source_children q = (Some left, Some right)"
    and left_edge: "comma_child (writer_value (comma_writer_advance action state)) (child_value left)"
    and right_edge: "comma_child (writer_value (comma_writer_advance action state)) (child_value right)"
  shows "comma_literal_path j (writer_value state) (comma_writer_point action state j) \<and>
    comma_literal_path (Suc (comma_writer_duration action state-j))
      (comma_writer_point action state j) (child_value (comma_future_source_child q)) \<and>
    ((comma_future_live_slot (class_of q) = 0 \<and> comma_future_source_child q = left) \<or>
     (comma_future_live_slot (class_of q) = 1 \<and> comma_future_source_child q = right)) \<and>
    class_of (comma_future_source_child q) \<in> live"
proof -
  note cut = comma_symbolic_writer_checked_cut[OF checked writer_source bound]
  show ?thesis
    by (rule selected_writer_fork_cut[OF source current_live ordered cut(1) cut(2)
      left_edge right_edge])
qed

theorem selected_source_dyadic_writer_cut:
  fixes child_value :: "'b \<Rightarrow> nat" and k :: nat
  defines "action \<equiv> comma_symbolic_writer_dyadic k comma_source_round_writer"
  assumes writer_source: "comma_source_writer_admitted state"
    and bound: "j \<le> comma_writer_duration action state"
    and source: "admitted q" and current_live: "class_of q \<in> live"
    and ordered: "source_children q = (Some left, Some right)"
    and left_edge: "comma_child (comma_source_writer_value (comma_writer_advance action state)) (child_value left)"
    and right_edge: "comma_child (comma_source_writer_value (comma_writer_advance action state)) (child_value right)"
  shows "comma_literal_path j (comma_source_writer_value state) (comma_writer_point action state j) \<and>
    comma_literal_path (Suc (comma_writer_duration action state-j))
      (comma_writer_point action state j) (child_value (comma_future_source_child q)) \<and>
    ((comma_future_live_slot (class_of q) = 0 \<and> comma_future_source_child q = left) \<or>
     (comma_future_live_slot (class_of q) = 1 \<and> comma_future_source_child q = right)) \<and>
    class_of (comma_future_source_child q) \<in> live"
proof -
  have checked: "comma_symbolic_writer_action_sound comma_source_writer_value
      comma_source_writer_admitted action"
    unfolding action_def
    by (rule comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound])
  show ?thesis
    by (rule selected_weighted_writer_cut[OF checked writer_source bound source current_live
      ordered left_edge right_edge])
qed

end

ML \<open>
  val checked = @{thms comma_symbolic_future_source.selected_weighted_writer_cut
    comma_symbolic_future_source.selected_source_dyadic_writer_cut};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Future weighted writer bridge"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in Future weighted bridge";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped Future weighted bridge proof" else ();
\<close>

end
