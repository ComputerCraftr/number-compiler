theory Comma_Symbolic_Future_Query_Seam
  imports Comma_Symbolic_Future_Writer.Comma_Symbolic_Future_Writer
begin

context comma_symbolic_future_writer
begin

text \<open>Expose the existing physical writer cut and first selected edge as
exact query equations. The premises are the admitted live source and the
writer locale; no bounded source closure or concrete graph is assumed.\<close>

lemma comma_symbolic_query_cut_unique:
  assumes source: "admitted q" and cut: "i \<le> duration q"
  shows "comma_symbolic_future_nth q i = point_at q i"
    and "comma_unique_literal_path i (physical q) (comma_symbolic_future_nth q i)"
proof -
  show point: "comma_symbolic_future_nth q i = point_at q i"
    by (subst comma_symbolic_future_nth.simps) (simp only: cut if_True)
  obtain target where unique: "comma_unique_literal_path i (physical q) target"
    using comma_unique_literal_path_prefix[OF writer_path[OF source] cut] by blast
  have exact: "point_at q i = target"
    by (rule comma_unique_literal_path_endpoint[OF unique writer_cut[OF source cut]])
  show "comma_unique_literal_path i (physical q) (comma_symbolic_future_nth q i)"
    using unique point exact by simp
qed

lemma comma_symbolic_query_first_stop:
  assumes source: "admitted q"
  shows "comma_symbolic_future_nth q (duration q) = endpoint q"
proof -
  have cut: "comma_literal_path (duration q) (physical q) (point_at q (duration q))"
    by (rule writer_cut[OF source]) simp
  have point: "point_at q (duration q) = endpoint q"
    by (rule comma_unique_literal_path_endpoint[OF writer_path[OF source] cut])
  show ?thesis using comma_symbolic_query_cut_unique(1)[where i="duration q", OF source] point by simp
qed

lemma comma_symbolic_query_selected_edge:
  assumes source: "admitted q" and live: "class_of q \<in> live"
  shows "comma_child (endpoint q) (physical (comma_future_source_child q))"
    and "comma_symbolic_future_nth q (Suc (duration q)) = physical (comma_future_source_child q)"
proof -
  let ?child = "comma_future_source_child q"
  have admitted_child: "admitted ?child" by (rule selected_physical_child(2)[OF source live])
  have edge: "comma_future_edge source_children q (comma_future_live_slot (class_of q)) = Some ?child"
    by (rule selected_physical_child(1)[OF source live])
  have slot: "comma_future_live_slot (class_of q) < 2" by (rule live_slot_exact(1)[OF live])
  show "comma_child (endpoint q) (physical ?child)"
    using writer_slots[OF source, of "physical ?child"] slot edge by blast
  have zero_bound: "0 \<le> duration ?child" by simp
  have initial: "point_at ?child 0 = physical ?child"
    using writer_cut[OF admitted_child zero_bound] by (cases rule: comma_literal_path.cases) auto
  have seam: "comma_symbolic_future_nth q (Suc (duration q)) = comma_symbolic_future_nth ?child 0"
    by (subst comma_symbolic_future_nth.simps) simp
  have start: "comma_symbolic_future_nth ?child 0 = point_at ?child 0"
    by (subst comma_symbolic_future_nth.simps) simp
  show "comma_symbolic_future_nth q (Suc (duration q)) = physical ?child"
    using seam start initial by simp
qed

end

ML \<open>
  val checked = @{thms comma_symbolic_future_writer.comma_symbolic_query_cut_unique
    comma_symbolic_future_writer.comma_symbolic_query_first_stop
    comma_symbolic_future_writer.comma_symbolic_query_selected_edge};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Rank-free writer query seams" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Rank-free writer query seams"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
