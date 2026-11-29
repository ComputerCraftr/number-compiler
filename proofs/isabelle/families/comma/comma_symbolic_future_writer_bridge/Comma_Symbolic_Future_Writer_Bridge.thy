theory Comma_Symbolic_Future_Writer_Bridge
  imports Comma_Symbolic_N2_First_Round.Comma_Symbolic_N2_Writer_Fork
    Comma_Symbolic_Future_Graph.Comma_Symbolic_Future_Source_Lift
begin

text \<open>Connect a source-authenticated unique live slot to a physical writer
cut. The locale supplies slot correspondence and liveness; the caller supplies
the exact physical cut and both ordered edges. No concrete quotient is assumed.\<close>

context comma_symbolic_future_source
begin

theorem selected_writer_fork_cut:
  fixes source_value :: "'b \<Rightarrow> nat"
  assumes source: "admitted q" and current_live: "class_of q \<in> live"
    and ordered: "source_children q = (Some left, Some right)"
    and prefix: "comma_literal_path j start point"
    and suffix: "comma_literal_path remaining point fork"
    and left_edge: "comma_child fork (source_value left)"
    and right_edge: "comma_child fork (source_value right)"
  shows "comma_literal_path j start point \<and>
    comma_literal_path (Suc remaining) point (source_value (comma_future_source_child q)) \<and>
    ((comma_future_live_slot (class_of q) = 0 \<and> comma_future_source_child q = left) \<or>
     (comma_future_live_slot (class_of q) = 1 \<and> comma_future_source_child q = right)) \<and>
    class_of (comma_future_source_child q) \<in> live"
proof -
  have slot: "comma_future_live_slot (class_of q) < 2"
    by (rule live_slot_exact(1)[OF current_live])
  note selected = selected_physical_child[OF source current_live]
  have cases: "comma_future_live_slot (class_of q) = 0 \<or>
      comma_future_live_slot (class_of q) = 1" using slot by arith
  have choice: "(comma_future_live_slot (class_of q) = 0 \<and> comma_future_source_child q = left) \<or>
      (comma_future_live_slot (class_of q) = 1 \<and> comma_future_source_child q = right)"
    using selected(1) ordered cases by (auto simp: comma_future_edge_def)
  have selected_edge: "comma_child fork (source_value (comma_future_source_child q))"
    using choice left_edge right_edge by blast
  have selected_suffix: "comma_literal_path (Suc remaining) point (source_value (comma_future_source_child q))"
    by (rule comma_literal_path_snoc[OF suffix selected_edge])
  show ?thesis using prefix selected_suffix choice selected(4) by blast
qed

theorem selected_n2_writer_fork_cut:
  fixes source_value :: "'b \<Rightarrow> nat"
  assumes source: "admitted q" and current_live: "class_of q \<in> live"
    and ordered: "source_children q = (Some north, Some zero)"
    and north: "source_value north = 6999999999999" and zero: "source_value zero = 7000000000000"
    and bound: "j \<le> 143298005692"
  shows "comma_literal_path j 19999999999 (comma_symbolic_n2_writer_point j) \<and>
    comma_literal_path (Suc (143298005692-j)) (comma_symbolic_n2_writer_point j)
      (source_value (comma_future_source_child q)) \<and>
    ((comma_future_live_slot (class_of q) = 0 \<and> comma_future_source_child q = north) \<or>
     (comma_future_live_slot (class_of q) = 1 \<and> comma_future_source_child q = zero)) \<and>
    class_of (comma_future_source_child q) \<in> live"
proof -
  note cut = comma_symbolic_n2_writer_cut_exact[OF bound]
  have edge_north: "comma_child 6999999999963 (source_value north)"
    using comma_symbolic_n2_fork_physical_edges(1) north by simp
  have edge_zero: "comma_child 6999999999963 (source_value zero)"
    using comma_symbolic_n2_fork_physical_edges(2) zero by simp
  show ?thesis
    by (rule selected_writer_fork_cut[OF source current_live ordered conjunct1[OF cut]
      conjunct2[OF cut] edge_north edge_zero])
qed

end

ML \<open>
  val checked = @{thms comma_symbolic_future_source.selected_writer_fork_cut
    comma_symbolic_future_source.selected_n2_writer_fork_cut};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Future writer bridge"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in Future writer bridge";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped Future writer bridge proof" else ();
\<close>

end
