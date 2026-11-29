theory Comma_Symbolic_Future_Writer
  imports Comma_Symbolic_Future_Physical.Comma_Symbolic_Future_Physical
begin

locale comma_symbolic_future_writer = comma_symbolic_future_source +
  fixes physical :: "'b \<Rightarrow> nat"
    and duration :: "'b \<Rightarrow> nat"
    and endpoint :: "'b \<Rightarrow> nat"
    and point_at :: "'b \<Rightarrow> nat \<Rightarrow> nat"
  assumes writer_path: "admitted q \<Longrightarrow>
      comma_unique_literal_path (duration q) (physical q) (endpoint q)"
    and writer_slots: "admitted q \<Longrightarrow>
      (comma_child (endpoint q) v \<longleftrightarrow>
        (\<exists>slot<2. \<exists>r. comma_future_edge source_children q slot = Some r \<and> v = physical r))"
    and writer_cut: "admitted q \<Longrightarrow> i \<le> duration q \<Longrightarrow>
      comma_literal_path i (physical q) (point_at q i)"
begin

text \<open>A query reads its cut within the current physical duration, or
subtracts that duration and one literal fork edge before entering the uniquely
live child. Termination follows from the remaining physical index.\<close>

function comma_symbolic_future_nth :: "'b \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_symbolic_future_nth q n =
    (if n \<le> duration q then point_at q n
     else comma_symbolic_future_nth (comma_future_source_child q) (n - Suc (duration q)))"
  by pat_completeness auto
termination
  by (relation "measure snd") auto

declare comma_symbolic_future_nth.simps [simp del]

lemma writer_physical_liveness:
  assumes "admitted q"
  shows "class_of q \<in> live \<longleftrightarrow> comma_literal_unbounded (physical q)"
proof (rule physical_live_iff_literal_unbounded[OF _ assms])
  fix source assume valid: "admitted source"
  show "\<exists>d u. comma_unique_literal_path d (physical source) u \<and>
      (\<forall>v. comma_child u v \<longleftrightarrow>
        (\<exists>slot<2. \<exists>r. comma_future_edge source_children source slot = Some r \<and> v = physical r))"
    by (intro exI[of _ "duration source"] exI[of _ "endpoint source"] conjI allI)
      (rule writer_path[OF valid], rule writer_slots[OF valid])
qed

theorem comma_symbolic_writer_exact:
  fixes stream :: "nat \<Rightarrow> nat"
  assumes source: "admitted q" and live_source: "class_of q \<in> live"
    and initial: "stream 0 = physical q"
    and edges: "\<And>j. comma_child (stream j) (stream (Suc j))"
  shows "comma_symbolic_future_nth q n = stream n"
  using source live_source initial edges
proof (induction n arbitrary: q stream rule: less_induct)
  case (less n)
  note valid = less.prems(1)
  note live = less.prems(2)
  let ?d = "duration q"
  let ?next = "comma_future_source_child q"
  have literal: "comma_literal_path i (physical q) (stream i)" for i
    using comma_infinite_literal_prefix[where path=stream and n=i, OF less.prems(4)] less.prems(3) by simp
  show ?case
  proof (cases "n \<le> ?d")
    case True
    obtain middle where prefix: "comma_unique_literal_path n (physical q) middle"
      using comma_unique_literal_path_prefix[OF writer_path[OF valid] True] by blast
    have writer: "point_at q n = middle"
      by (rule comma_unique_literal_path_endpoint[OF prefix writer_cut[OF valid True]])
    have stream: "stream n = middle"
      by (rule comma_unique_literal_path_endpoint[OF prefix literal])
    show ?thesis by (subst comma_symbolic_future_nth.simps) (simp only: True if_True writer stream)
  next
    case False
    have end_value: "stream ?d = endpoint q"
      by (rule comma_unique_literal_path_endpoint[OF writer_path[OF valid] literal])
    have edge: "comma_child (endpoint q) (stream (Suc ?d))"
      using less.prems(4)[of ?d] end_value by simp
    obtain slot r where slot: "slot < 2"
      and child: "comma_future_edge source_children q slot = Some r"
      and child_value: "stream (Suc ?d) = physical r"
      using writer_slots[OF valid, of "stream (Suc ?d)"] edge by blast
    have admitted_child: "admitted r" by (rule source_child_admitted[OF valid child])
    let ?tail = "\<lambda>i. stream (Suc ?d+i)"
    have tail_initial: "?tail 0 = physical r" using child_value by simp
    have tail_edges: "comma_child (?tail j) (?tail (Suc j))" for j
      by (simp only: add_Suc_right less.prems(4))
    have future: "comma_literal_unbounded (physical r)"
      by (rule comma_literal_infinite_path_unbounded[where path="?tail", OF tail_initial tail_edges])
    have live_child: "class_of r \<in> live"
      by (rule iffD2[OF writer_physical_liveness[OF admitted_child] future])
    have class_edge: "comma_future_edge class_children (class_of q) slot = Some (class_of r)"
      using source_slots_exact[OF valid slot] child by simp
    have selected_slot: "slot = comma_future_live_slot (class_of q)"
      by (rule live_slot_exact(4)[OF live slot class_edge live_child])
    have selected_edge: "comma_future_edge source_children q (comma_future_live_slot (class_of q)) = Some ?next"
      by (rule selected_physical_child(1)[OF valid live])
    have child_eq: "?next = r" using selected_edge child selected_slot by simp
    have smaller: "n - Suc ?d < n" using False by arith
    have seam: "Suc ?d + (n - Suc ?d) = n" using False by arith
    have remainder: "comma_symbolic_future_nth r (n - Suc ?d) = ?tail (n - Suc ?d)"
      by (rule less.IH[OF smaller admitted_child live_child tail_initial tail_edges])
    show ?thesis by (subst comma_symbolic_future_nth.simps)
      (simp only: False if_False child_eq remainder seam)
  qed
qed

end

ML \<open>
  val checked = @{thms comma_symbolic_future_writer.writer_physical_liveness
    comma_symbolic_future_writer.comma_symbolic_writer_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Exact symbolic nth writer" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact symbolic nth writer"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
