theory Comma_M204_MDD_Lookup_Alignment
  imports Comma_Symbolic_Future_MDD_Mask_Sparse_Issuer.Comma_M204_MDD_Mask_Sparse_Issuer
begin

text \<open>Advance a sparse row cursor monotonically as the requested labels
increase. This is an exact lookup equality, not a source or graph certificate.\<close>

fun comma_mdd_lookup_advance :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list" where
  "comma_mdd_lookup_advance [] cid = []"
| "comma_mdd_lookup_advance ((key,bits)#rows) cid =
    (if key < cid then comma_mdd_lookup_advance rows cid else (key,bits)#rows)"

fun comma_mdd_lookup_align :: "(nat \<times> nat) list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "comma_mdd_lookup_align rows [] = []"
| "comma_mdd_lookup_align rows (cid#labels) =
    (let suffix = comma_mdd_lookup_advance rows cid in
      comma_mdd_sparse_mask_lookup suffix cid # comma_mdd_lookup_align suffix labels)"

lemma comma_mdd_lookup_advance_exact:
  assumes "cid \<le> query"
  shows "comma_mdd_sparse_mask_lookup (comma_mdd_lookup_advance rows cid) query =
    comma_mdd_sparse_mask_lookup rows query"
proof (induction rows)
  case Nil
  then show ?case by simp
next
  case (Cons entry rows)
  obtain key bits where pair: "entry = (key,bits)" by (cases entry) auto
  show ?case
  proof (cases "key < cid")
    case True
    have less: "key < query" by (rule less_le_trans[OF True assms])
    have reverse: "\<not> query < key" by (rule less_not_sym[OF less])
    have distinct: "query \<noteq> key" using less by auto
    show ?thesis using Cons.IH
      by (simp only: pair comma_mdd_lookup_advance.simps comma_mdd_sparse_mask_lookup.simps
        True reverse distinct if_True if_False)
  next
    case False
    then show ?thesis by (simp only: pair comma_mdd_lookup_advance.simps if_False)
  qed
qed

theorem comma_mdd_lookup_align_exact:
  assumes "sorted_wrt (<) labels"
  shows "comma_mdd_lookup_align rows labels = map (comma_mdd_sparse_mask_lookup rows) labels"
  using assms
proof (induction labels arbitrary: rows)
  case Nil
  then show ?case by simp
next
  case (Cons cid labels)
  have sorted: "sorted_wrt (<) labels" and greater: "\<forall>q\<in>set labels. cid < q"
    using Cons.prems by simp_all
  let ?suffix = "comma_mdd_lookup_advance rows cid"
  have maps: "map (comma_mdd_sparse_mask_lookup ?suffix) labels =
      map (comma_mdd_sparse_mask_lookup rows) labels"
  proof (rule map_cong)
    show "labels = labels" by (rule refl)
    fix x assume member: "x \<in> set labels"
    have "cid < x" by (rule bspec[OF greater member])
    then have "cid \<le> x" by (rule less_imp_le)
    then show "comma_mdd_sparse_mask_lookup ?suffix x = comma_mdd_sparse_mask_lookup rows x"
      by (rule comma_mdd_lookup_advance_exact)
  qed
  show ?case using Cons.IH[OF sorted, of ?suffix] maps
    comma_mdd_lookup_advance_exact[of cid cid rows] by (simp add: Let_def)
qed

lemma comma_mdd_lookup_align_cursor:
  assumes "comma_mdd_lookup_advance rows cid = suffix"
  shows "comma_mdd_lookup_align rows (cid#labels) =
    comma_mdd_sparse_mask_lookup suffix cid # comma_mdd_lookup_align suffix labels"
  using assms by (simp only: comma_mdd_lookup_align.simps Let_def)

lemma comma_mdd_lookup_align_fixture:
  "comma_mdd_lookup_align [(2,10),(5,30),(9,50)] [1,2,3,5,8,9,10] =
    [0,10,0,30,0,50,0]"
  by (simp add: Let_def)

ML_file "lookup_alignment.ML"
ML_file "aligned_parent.ML"

ML \<open>
  val ctxt = @{context};
  val rows = @{term "[(2,10),(5,30),(9,50)] :: (nat \<times> nat) list"};
  val labels = @{term "[1,2,3,5,8,9,10] :: nat list"};
  val exact = Comma_MDD_Lookup_Alignment.issue ctxt rows labels;
  val projected = Comma_MDD_Lookup_Alignment.project ctxt rows labels exact;
  val expected = @{term "[0,10,0,30,0,50,0] :: nat list"};
  val _ = if Thm.term_of (Thm.rhs_of exact) aconv expected andalso
      null (Thm.hyps_of exact) andalso Thm.nprems_of exact = 0 andalso
      null (Thm.tpairs_of exact) andalso null (Thm_Deps.all_oracles [exact]) andalso
      not (Thm_Deps.has_skip_proof [exact]) andalso length projected = 7 andalso
      forall (fn fact => null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso
        null (Thm.tpairs_of fact)) projected then ()
    else error "MDD lookup alignment fixture did not issue a clean exact equality";
  val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192};
  val full = Thm.term_of (Thm.rhs_of (#guard guards 1 0 0));
  val children = [0,5,1,78,11,1,1,1,304,1,1];
  val ids = [0,1,5,11,78,304];
  val input = map (fn cid => (cid, [(cid,full)])) ids;
  val parent = Comma_MDD_Aligned_Parent.issue ctxt
    {period=11,children=children,labels=ids,child_rows=input};
  val parent_expected = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
    Simplifier.add_simp @{thm comma_m204_branch_4716_literal_masks_def})
    (Thm.cterm_of ctxt @{term comma_m204_branch_4716_literal_masks});
  val _ = if Thm.term_of (Thm.rhs_of parent) aconv Thm.term_of (Thm.rhs_of parent_expected) andalso
      null (Thm.hyps_of parent) andalso Thm.nprems_of parent = 0 andalso
      null (Thm.tpairs_of parent) andalso null (Thm_Deps.all_oracles [parent]) andalso
      not (Thm_Deps.has_skip_proof [parent]) then ()
    else error "Aligned MDD parent differs from the checked 4716 fixture";
\<close>

ML \<open>
  val checked = @{thms comma_mdd_lookup_advance_exact comma_mdd_lookup_align_exact
    comma_mdd_lookup_align_cursor comma_mdd_lookup_align_fixture};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "MDD sparse lookup alignment" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "MDD sparse lookup alignment"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
