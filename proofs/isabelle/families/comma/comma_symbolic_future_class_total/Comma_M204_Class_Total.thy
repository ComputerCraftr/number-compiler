theory Comma_M204_Class_Total
  imports Comma_Symbolic_Future_Class_Indexed_Wellformed.Comma_M204_Candidate_Indexed_Wellformed
begin

definition comma_m204_class_payload_bounded :: "nat \<Rightarrow> bool" where
  "comma_m204_class_payload_bounded index =
    (case comma_m204_candidate_nodes ! index of Comma_CRT_MDD_Leaf cid \<Rightarrow> cid < 4716
     | Comma_CRT_MDD_Branch _ _ \<Rightarrow> True)"

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Future_Class_Total"
    "future" NONE NONE "class-payload-bounds" (fn _ =>
  let
    val ctxt = Local_Theory.target_of lthy
    val (table, size, lookup) =
      (case !Comma_M204_Table_Lookup.state of
        SOME data => data
      | NONE => error "Published candidate class lookup is unavailable")
    val _ = if table aconv @{term comma_m204_candidate_nodes} andalso
        Thm.prop_of size aconv @{prop "length comma_m204_candidate_nodes = 6202"} andalso
        Thm.nprems_of size = 0 andalso null (Thm.hyps_of size) andalso null (Thm.tpairs_of size)
      then () else error "Candidate class lookup names a different table or extent"
    val nat = HOLogic.mk_number @{typ nat}
    val nth = @{term "(!) :: nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat comma_crt_mdd_node"}
    val predicate = @{term comma_m204_class_payload_bounded}
    val base = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
      @{thms comma_m204_class_payload_bounded_def comma_crt_mdd_node.case}
    fun prove_item index =
      let
        val _ = if index mod 1024 = 0 then
          Comma_Proof_Profile.report ("M204 class payload bound index=" ^ Int.toString index)
          else ()
        val i = nat index
        val equation = Comma_Selected_List_Conversion.validate_equation (nth $ table $ i) (lookup index)
        val context = base |> Simplifier.add_simps [equation]
      in Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (predicate $ i))
        (fn _ => simp_tac context 1) end
    val successors = Comma_Selected_List_Conversion.make_successor_cache ctxt 6202
    val checked = Comma_Selected_List_Conversion.prove_indexed_list_all
      {ctxt=ctxt, predicate=predicate, bound=6202, prove_item=prove_item,
       zero_fact= @{thm comma_indexed_all_zero}, step_fact= @{thm comma_indexed_all_Suc},
       successor_equation= #equation successors}
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_m204_all_class_payloads_bounded", []), [checked]) lthy
  in lthy' end)
\<close>

lemma comma_m204_supported_class_payload_bounded:
  assumes "comma_crt_mdd_payload_support comma_m204_candidate_nodes node_id cid"
  shows "cid < 4716"
  using assms
proof (induction rule: comma_crt_mdd_payload_support.induct)
  case (payload_support_leaf node_id payload)
  have "comma_m204_class_payload_bounded node_id"
    using payload_support_leaf.hyps(1) comma_m204_candidate_nodes_size
      comma_m204_all_class_payloads_bounded by (auto simp: list_all_iff)
  then show ?case using payload_support_leaf.hyps(2)
    by (simp add: comma_m204_class_payload_bounded_def)
next
  case payload_support_branch
  show ?case by (rule payload_support_branch.IH)
qed

lemma comma_m204_candidate_roots_bounded:
  shows "length comma_m204_candidate_roots = 16"
    and "list_all (\<lambda>r. r < length comma_m204_candidate_nodes) comma_m204_candidate_roots"
  by (simp_all add: comma_m204_candidate_roots_def comma_m204_candidate_nodes_size)

theorem comma_m204_class_total_on_boundary:
  assumes "2 \<le> a" "a \<le> 9"
  shows "\<exists>cid<4716.
    comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,phase) = Some cid"
proof -
  let ?nodes = comma_m204_candidate_nodes
  let ?roots = comma_m204_candidate_roots
  let ?index = "case kind of Comma_N \<Rightarrow> a-2 | Comma_Z \<Rightarrow> 8+(a-2)"
  let ?node = "?roots ! ?index"
  have north_index: "a-2 < 16" using assms by arith
  have zero_index: "8+(a-2) < 16" using assms by arith
  have idx: "?index < length ?roots"
    using north_index zero_index by (cases kind) (simp_all add: comma_m204_candidate_roots_bounded(1))
  have root_bound: "?node < length ?nodes"
    using nth_mem[OF idx] comma_m204_candidate_roots_bounded(2)
    by (auto simp: list_all_iff)
  note wf = comma_m204_candidate_table_indexed_wellformed
  obtain cid where phase_eval: "comma_crt_mdd_eval_phase [3,4,7,11] ?nodes phase ?node = Some cid"
    using comma_crt_mdd_eval_phase_total[OF wf root_bound] by blast
  have raw: "comma_crt_mdd_eval_raw [3,4,7,11] ?nodes (\<lambda>_. phase) ?node = Some cid"
    using phase_eval wf by (simp only: comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def if_True)
  have bound: "cid < 4716"
    by (rule comma_m204_supported_class_payload_bounded[
      OF comma_crt_mdd_eval_raw_some_supported[OF wf root_bound raw]])
  have lookup: "comma_symbolic_future_class ?nodes ?roots (kind,a,phase) = Some cid"
    using assms phase_eval comma_m204_candidate_roots_bounded(1)
    by (simp add: comma_symbolic_future_class_def)
  show ?thesis using bound lookup by blast
qed

ML \<open>
  val checked = @{thms comma_m204_all_class_payloads_bounded comma_m204_supported_class_payload_bounded
    comma_m204_candidate_roots_bounded comma_m204_class_total_on_boundary};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 total bounded class lookup" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "M204 class totality excludes retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
