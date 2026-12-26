theory Comma_Marker_Global_Unique
  imports Comma_Marker_Rejected_Exit.Comma_Marker_Rejected_Exit
begin

text \<open>Global uniqueness concerns actual live marker representatives. The
finite carrier and incoming-edge law suffice; no historical class keys,
cycle table or enumeration of boundary heads is used.\<close>

lemma comma_finite_injective_path_return:
  fixes edge :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and path :: "nat \<Rightarrow> 'a"
  assumes finite: "finite carrier"
    and admitted: "\<And>n. path n \<in> carrier"
    and incoming: "\<And>a b t. edge a t \<Longrightarrow> edge b t \<Longrightarrow> a = b"
    and edges: "\<And>i. edge (path i) (path (Suc i))"
  obtains d where "0 < d" "path 0 = path d"
proof -
  have range: "finite (range path)"
    by (rule finite_subset[OF _ finite]) (use admitted in auto)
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
  then show thesis by (rule that[OF positive])
qed

theorem comma_marker_live_successor_unique:
  assumes source: "source \<in> comma_marker_carrier"
    and edges: "comma_marker_edge source left" "comma_marker_edge source right"
    and alive: "comma_marker_live_rep (left,p)" "comma_marker_live_rep (right,q)"
  shows "left = right"
proof -
  obtain physical where initial: "physical 0 = (left,p)"
    and physical: "\<And>i. comma_marker_live_rep (physical i) \<and>
      comma_marker_rep_edge (physical i) (physical (Suc i))"
    using comma_marker_live_rep_infinite_path[OF alive(1)] by blast
  let ?tail = "\<lambda>i. fst (physical i)"
  have tail_edges: "comma_marker_admitted_edge (?tail i) (?tail (Suc i))" for i
    by (rule comma_marker_project_live_edge[OF conjunct1[OF physical[of i]] conjunct2[OF physical[of i]]])
  let ?path = "\<lambda>i. case i of 0 \<Rightarrow> source | Suc j \<Rightarrow> ?tail j"
  have path_edges: "comma_marker_admitted_edge (?path i) (?path (Suc i))" for i
    using source edges(1) initial tail_edges by (cases i) auto
  have admitted: "?path i \<in> comma_marker_carrier" for i
    using path_edges[of i] by simp
  have incoming: "a = b" if "comma_marker_admitted_edge a target"
      "comma_marker_admitted_edge b target" for a b target
    using that by (auto simp: comma_marker_edge_def intro: comma_actual_marker_incoming_injective)
  obtain d where positive: "0 < d" and returned: "?path 0 = ?path d"
    by (rule comma_finite_injective_path_return[where path="?path" and edge=comma_marker_admitted_edge,
        OF comma_marker_carrier_finite admitted incoming path_edges]) blast
  let ?S = "range ?path"
  have finite: "finite ?S"
    by (rule finite_subset[OF _ comma_marker_carrier_finite]) (use admitted in auto)
  have subset: "?S \<subseteq> comma_marker_carrier" using admitted by auto
  have previous: "\<exists>y\<in>?S. comma_marker_edge y x" if "x \<in> ?S" for x
  proof -
    from that obtain n where x: "x = ?path n" by (rule imageE) blast
    show ?thesis
    proof (cases n)
      case 0
      obtain j where d: "d = Suc j" using positive by (cases d) auto
      have "comma_marker_edge (?path j) x" using path_edges[of j] returned x 0 d by simp
      then show ?thesis by blast
    next
      case (Suc j)
      have "comma_marker_edge (?path j) x" using path_edges[of j] x Suc by simp
      then show ?thesis by blast
    qed
  qed
  have successor: "\<exists>y\<in>?S. comma_marker_edge x y" if "x \<in> ?S" for x
  proof -
    from that obtain n where "x = ?path n" by (rule imageE) blast
    then show ?thesis using path_edges[of n] by blast
  qed
  have source_member: "source \<in> ?S"
    using rangeI[where f="?path" and x=0] by simp
  have left_member: "left \<in> ?S"
    using rangeI[where f="?path" and x="Suc 0"] initial by simp
  have inside_incoming: "a = b" if "a \<in> ?S" "b \<in> ?S" "target \<in> ?S"
      "comma_marker_edge a target" "comma_marker_edge b target" for a b target
    by (rule incoming[where target=target]) (use that subset in blast)+
  show ?thesis
  proof (cases "right \<in> ?S")
    case True
    show ?thesis by (rule comma_finite_marker_unique_internal_successor
      [OF finite previous successor inside_incoming source_member left_member True edges])
  next
    case False
    have pred: "\<exists>y\<in>?S. comma_marker_admitted_edge y x" if "x \<in> ?S" for x
      using previous[OF that] subset by blast
    have "\<not> comma_marker_live_rep (right,q)"
      by (rule comma_marker_exit_reachable_rejected
        [OF source source_member pred edges(2) False comma_marker_walk.zero])
    with alive(2) show ?thesis by contradiction
  qed
qed

ML \<open>
  val checked = @{thms comma_finite_injective_path_return comma_marker_live_successor_unique};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Global physical marker successor" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted global marker successor";
\<close>

end
