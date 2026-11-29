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

definition comma_symbolic_writer_append_child ::
    "('s \<Rightarrow> nat) \<Rightarrow> ('s \<Rightarrow> 's) \<Rightarrow>
      's comma_symbolic_writer_action \<Rightarrow> 's comma_symbolic_writer_action" where
  "comma_symbolic_writer_append_child value selected action =
    \<lparr>comma_writer_advance = selected,
     comma_writer_duration = (\<lambda>s. Suc (comma_writer_duration action s)),
     comma_writer_point = (\<lambda>s i. if i \<le> comma_writer_duration action s
        then comma_writer_point action s i else value (selected s))\<rparr>"

lemma comma_symbolic_writer_append_child_duration:
  "0 < comma_writer_duration (comma_symbolic_writer_append_child value selected action) s"
  by (simp add: comma_symbolic_writer_append_child_def)

theorem comma_symbolic_writer_append_child_sound:
  assumes sound: "comma_symbolic_writer_action_sound value admitted action"
    and selected_admitted: "\<And>s. admitted s \<Longrightarrow> admitted (selected s)"
    and child: "\<And>s. admitted s \<Longrightarrow>
      comma_child (value (comma_writer_advance action s)) (value (selected s))"
  shows "comma_symbolic_writer_action_sound value admitted
    (comma_symbolic_writer_append_child value selected action)"
  unfolding comma_symbolic_writer_action_sound_def
proof (intro allI impI)
  fix s
  assume source: "admitted s"
  let ?extended = "comma_symbolic_writer_append_child value selected action"
  let ?duration = "comma_writer_duration action s"
  let ?terminal = "value (comma_writer_advance action s)"
  have first: "comma_writer_point action s 0 = value s"
    and terminal: "comma_writer_point action s ?duration = ?terminal"
    using sound source by (simp_all add: comma_symbolic_writer_action_sound_def)
  have end_to_child: "comma_child ?terminal (value (selected s))"
    by (rule child[OF source])
  have cut: "comma_literal_path i (value s) (comma_writer_point ?extended s i) \<and>
      comma_literal_path (Suc ?duration - i) (comma_writer_point ?extended s i) (value (selected s))"
    if within: "i \<le> Suc ?duration" for i
  proof (cases "i \<le> ?duration")
    case True
    have prefix: "comma_literal_path i (value s) (comma_writer_point action s i)"
      and suffix: "comma_literal_path (?duration-i) (comma_writer_point action s i) ?terminal"
      using comma_symbolic_writer_checked_cut[OF sound source True] by blast+
    have extended_suffix: "comma_literal_path (Suc (?duration-i)) (comma_writer_point action s i)
        (value (selected s))"
      by (rule comma_literal_path_snoc[OF suffix end_to_child])
    have "Suc ?duration - i = Suc (?duration-i)" using True by arith
    with prefix extended_suffix True show ?thesis
      by (simp add: comma_symbolic_writer_append_child_def)
  next
    case False
    have index: "i = Suc ?duration" using within False by arith
    have before: "comma_literal_path ?duration (value s) ?terminal"
      using comma_symbolic_writer_checked_cut[OF sound source, of ?duration] terminal by simp
    have path: "comma_literal_path (Suc ?duration) (value s) (value (selected s))"
      by (rule comma_literal_path_snoc[OF before end_to_child])
    show ?thesis using path index by (simp add: comma_symbolic_writer_append_child_def comma_literal_path.zero)
  qed
  show "admitted (comma_writer_advance ?extended s) \<and>
      comma_writer_point ?extended s 0 = value s \<and>
      comma_writer_point ?extended s (comma_writer_duration ?extended s) =
        value (comma_writer_advance ?extended s) \<and>
      (\<forall>i\<le>comma_writer_duration ?extended s.
        comma_literal_path i (value s) (comma_writer_point ?extended s i) \<and>
        comma_literal_path (comma_writer_duration ?extended s-i)
          (comma_writer_point ?extended s i) (value (comma_writer_advance ?extended s)))"
    using selected_admitted[OF source] first cut
    by (auto simp: comma_symbolic_writer_append_child_def)
qed

ML \<open>
  val checked = @{thms comma_symbolic_future_source.selected_weighted_writer_cut
    comma_symbolic_future_source.selected_source_dyadic_writer_cut
    comma_symbolic_writer_append_child_duration comma_symbolic_writer_append_child_sound};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Future weighted writer bridge"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in Future weighted bridge";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped Future weighted bridge proof" else ();
\<close>

end
