theory Comma_Finite_Injective_Rejection
  imports Main
begin

ML_file "../../../shared/arithmetic/comma_entry_arithmetic/Proof_Dependency_Audit.ML"

text \<open>A finite successor-closed carrier with unique incoming edges
rejects any path that leaves a predecessor-closed cycle carrier. This is a
generic lemma; actual physical edge injection and carrier closure remain
separate obligations.\<close>

lemma comma_injective_edge_path_rewind:
  fixes edge :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and path :: "nat \<Rightarrow> 'a"
  assumes incoming: "\<And>a b t. edge a t \<Longrightarrow> edge b t \<Longrightarrow> a = b"
    and edges: "\<And>i. edge (path i) (path (Suc i))"
    and equal: "path k = path (k+d)"
  shows "path 0 = path d"
  using equal
proof (induction k)
  case 0 then show ?case by simp
next
  case (Suc k)
  have same: "path (Suc k) = path (Suc (k+d))" using Suc.prems by simp
  have "path k = path (k+d)"
    by (rule incoming[OF edges[of k]]) (use edges[of "k+d"] same in simp)
  then show ?case by (rule Suc.IH)
qed

theorem comma_finite_injective_rejected_edge:
  fixes edge :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and path :: "nat \<Rightarrow> 'a"
  assumes finite: "finite carrier"
    and closed: "\<And>x y. x \<in> carrier \<Longrightarrow> edge x y \<Longrightarrow> y \<in> carrier"
    and incoming: "\<And>a b t. edge a t \<Longrightarrow> edge b t \<Longrightarrow> a = b"
    and cycle_predecessor: "\<And>x. x \<in> cycle \<Longrightarrow> \<exists>y\<in>cycle. edge y x"
    and start: "path 0 \<in> carrier" "path 0 \<in> cycle" "path 1 \<notin> cycle"
    and edges: "\<And>i. edge (path i) (path (Suc i))"
  shows False
proof -
  have in_carrier: "path n \<in> carrier" for n
  proof (induction n)
    case 0 show ?case by (rule start(1))
  next
    case (Suc n)
    show ?case by (rule closed[OF Suc.IH edges])
  qed
  have outside: "path (Suc n) \<notin> cycle" for n
  proof (induction n)
    case 0 then show ?case using start(3) by simp
  next
    case (Suc n)
    show ?case
    proof
      assume member: "path (Suc (Suc n)) \<in> cycle"
      obtain previous where previous: "previous \<in> cycle" "edge previous (path (Suc (Suc n)))"
        using cycle_predecessor[OF member] by blast
      have "path (Suc n) = previous"
        by (rule incoming[OF edges[of "Suc n"] previous(2)])
      with previous Suc.IH show False by simp
    qed
  qed
  have range: "finite (range path)"
    by (rule finite_subset[OF _ finite]) (use in_carrier in auto)
  have not_inj: "\<not> inj path"
  proof
    assume injective: "inj path"
    have image: "finite (path ` (UNIV :: nat set))" using range by simp
    have "finite (UNIV :: nat set)" by (rule finite_imageD[OF image]) (use injective in simp)
    then show False by simp
  qed
  obtain i j where different: "i \<noteq> j" and equal: "path i = path j"
    using not_inj by (auto simp: inj_on_def)
  consider (ij) "i < j" | (ji) "j < i" using different by arith
  then obtain k d where positive: "0 < d" and repeated: "path k = path (k+d)"
  proof cases
    case ij
    have positive: "0 < j-i" using ij by simp
    have repeat: "path i = path (i+(j-i))" using equal ij by simp
    show thesis by (rule that[OF positive repeat])
  next
    case ji
    have positive: "0 < i-j" using ji by simp
    have repeat: "path j = path (j+(i-j))" using equal ji by simp
    show thesis by (rule that[OF positive repeat])
  qed
  have "path 0 = path d"
    by (rule comma_injective_edge_path_rewind[where edge=edge and path=path and k=k and d=d,
        OF incoming edges repeated])
  moreover obtain n where "d = Suc n" using positive by (cases d) auto
  ultimately show False using start(2) outside by simp
qed

ML \<open>
  val checked = @{thms comma_injective_edge_path_rewind comma_finite_injective_rejected_edge};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Finite injective rejection" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Finite injective rejection"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
