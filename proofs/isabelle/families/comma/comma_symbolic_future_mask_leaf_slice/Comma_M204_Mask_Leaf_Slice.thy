theory Comma_M204_Mask_Leaf_Slice
  imports Comma_Symbolic_Future_Class_Indexed_Wellformed.Comma_M204_Candidate_Indexed_Wellformed
begin

text \<open>Grouped multi-output support for an actual CRT branch with leaf
children. One theorem covers every class and phase at that branch. No physical
occurrence is traversed, and the seed supplies only lookup requests: the node
and every leaf are authenticated against the shared HOL table.\<close>

lemma comma_crt_mdd_leaf_branch_group:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and bound: "node_id < length nodes"
    and branch: "nodes ! node_id = Comma_CRT_MDD_Branch axis children"
    and leaves: "\<forall>child \<in> set children. nodes ! child = Comma_CRT_MDD_Leaf child"
  shows "comma_crt_mdd_eval_phase radices nodes p node_id =
    Some (children ! (p mod (radices ! axis)))"
proof -
  note facts = comma_crt_mdd_branch_facts[OF wf bound branch]
  let ?child = "children ! (p mod (radices ! axis))"
  have index: "p mod (radices ! axis) < length children" using facts by simp
  have member: "?child \<in> set children" by (rule nth_mem[OF index])
  have child_smaller: "?child < node_id" using facts(4) member by blast
  have child_bound: "?child < length nodes" using child_smaller bound by arith
  have leaf: "nodes ! ?child = Comma_CRT_MDD_Leaf ?child" using leaves member by blast
  have raw: "comma_crt_mdd_eval_raw radices nodes (\<lambda>_. p) ?child = Some ?child"
    by (rule comma_crt_mdd_eval_raw_leaf[OF child_bound leaf])
  show ?thesis using comma_crt_mdd_eval_raw_branch_selected[OF wf bound branch, of "\<lambda>_. p"] raw
    by (simp add: comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def wf)
qed

lemma comma_crt_mdd_leaf_branch_support:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and bound: "node_id < length nodes"
    and branch: "nodes ! node_id = Comma_CRT_MDD_Branch axis children"
    and leaves: "\<forall>child \<in> set children. nodes ! child = Comma_CRT_MDD_Leaf child"
  shows "{p \<in> {0..<924}. comma_crt_mdd_eval_phase radices nodes p node_id = Some cid} =
    {p \<in> {0..<924}. children ! (p mod (radices ! axis)) = cid}"
  using comma_crt_mdd_leaf_branch_group[OF wf bound branch leaves]
  by auto

lemma comma_mdd_identity_leaves_from_list_all:
  assumes "list_all (\<lambda>child. nodes ! child = Comma_CRT_MDD_Leaf child) children"
  shows "\<forall>child \<in> set children. nodes ! child = Comma_CRT_MDD_Leaf child"
  using assms by (simp add: list_all_iff)

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Future_Mask_Leaf_Slice"
    "future" NONE NONE "multi-class-leaf-branches" (fn _ =>
  let
    val ctxt = Local_Theory.target_of lthy
    val (table, size, lookup) =
      (case !Comma_M204_Table_Lookup.state of
        SOME data => data | NONE => error "M204 table lookup unavailable")
    val _ = if table aconv @{term comma_m204_candidate_nodes} andalso
        Thm.prop_of size aconv @{prop "length comma_m204_candidate_nodes = 6202"}
      then () else error "Unexpected candidate table"
    val seeds = Vector.fromList (Comma_Future_M204_Candidate_Data.classes_seeds ())
    val nat = HOLogic.mk_number @{typ nat}
    val nth_node = @{term "(!) :: nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat comma_crt_mdd_node"}
    fun equation i = Comma_Selected_List_Conversion.validate_equation
      (nth_node $ table $ nat i) (lookup i)
    fun prove index =
      let
        val (axis, ids) = (case Vector.sub (seeds, index) of
          Comma_CRT_MDD_Arena.Seed_Branch item => item
        | _ => error "Expected CRT branch")
        val _ = if forall (fn i => Vector.sub (seeds,i) = Comma_CRT_MDD_Arena.Seed_Leaf i) ids
          then () else error "Expected identity-payload leaves"
        val children = HOLogic.mk_list @{typ nat} (map nat ids)
        val radix = nth [3,4,7,11] axis
        val eval = @{term "comma_crt_mdd_eval_phase :: nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option"} $ @{term "[3,4,7,11] :: nat list"} $ table
        val child = @{term "(!) :: nat list \<Rightarrow> nat \<Rightarrow> nat"} $ children $
          (@{term "(mod) :: nat \<Rightarrow> nat \<Rightarrow> nat"} $ Bound 0 $ nat radix)
        val expected = HOLogic.mk_Trueprop (HOLogic.mk_all ("p", @{typ nat},
          HOLogic.mk_eq (eval $ Bound 0 $ nat index, (@{term "Some :: nat \<Rightarrow> nat option"} $ child))))
        val context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
          ([size, equation index] @ map equation ids)
        val bound_prop = HOLogic.mk_Trueprop
          (@{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ nat index $
            (@{term "length :: nat comma_crt_mdd_node list \<Rightarrow> nat"} $ table))
        val bound = Goal.prove ctxt [] [] bound_prop (fn _ => simp_tac context 1)
        val branch = equation index RS @{thm meta_eq_to_obj_eq}
        val leaf_predicate = @{term "\<lambda>child. comma_m204_candidate_nodes ! child = Comma_CRT_MDD_Leaf child"}
        val leaf_facts = map (fn child => equation child RS @{thm meta_eq_to_obj_eq}) ids
        val leaf_all = Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "M204 exact identity leaves"
          leaf_predicate (map nat ids) leaf_facts
        val leaves = @{thm comma_mdd_identity_leaves_from_list_all} OF [leaf_all]
        val concrete = Drule.infer_instantiate ctxt
          [(("radices",0),Thm.cterm_of ctxt @{term "[3,4,7,11] :: nat list"}),
           (("nodes",0),Thm.cterm_of ctxt table),
           (("node_id",0),Thm.cterm_of ctxt (nat index)),
           (("axis",0),Thm.cterm_of ctxt (nat axis)),
           (("children",0),Thm.cterm_of ctxt children)]
          @{thm comma_crt_mdd_leaf_branch_group}
        val fact = concrete OF [@{thm comma_m204_candidate_table_indexed_wellformed}, bound, branch, leaves]
        val radix_prop = HOLogic.mk_Trueprop (HOLogic.mk_eq
          (@{term "(!) :: nat list \<Rightarrow> nat \<Rightarrow> nat"} $
            @{term "[3,4,7,11] :: nat list"} $ nat axis, nat radix))
        val radix_context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps @{thms nth_Cons' nth_Cons_0 nth_Cons_Suc}
        val radix_eq = Goal.prove ctxt [] [] radix_prop (fn _ => simp_tac radix_context 1)
        val normalized = Simplifier.full_simplify
          (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp radix_eq) fact
        val result = Goal.prove ctxt [] [] expected (fn _ =>
          resolve_tac ctxt [@{thm allI}] 1 THEN resolve_tac ctxt [normalized] 1)
        val _ = Comma_Proof_Profile.report ("M204 grouped support branch=" ^ Int.toString index)
      in result end
    val receipts = map prove (4716 upto 4722)
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_m204_n2_leaf_branch_groups", []), receipts) lthy
  in lthy' end)
\<close>

ML \<open>
  val checked = @{thms comma_crt_mdd_leaf_branch_group comma_crt_mdd_leaf_branch_support
    comma_m204_n2_leaf_branch_groups};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "N2 grouped multi-output branch supports" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 grouped branch support"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
