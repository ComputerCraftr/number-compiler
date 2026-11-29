theory Comma_M204_Candidate_Table
  imports Comma_Symbolic_Future_Class.Comma_Symbolic_Future_Class
begin

text \<open>Load the existing untrusted proposal and construct its complete HOL
 table. The definition and selected-path facts authenticate proposal lookup,
 not physical source correspondence or liveness.\<close>

ML_file "../comma_crt_mdd/crt_mdd_arena.ML"
ML_file "../comma_crt_mdd/crt_mdd_proof_utils.ML"
ML_file "../comma_crt_mdd/crt_balanced_table.ML"
ML_file "../comma_symbolic_future_class/m204_candidate_data.ML"

ML \<open>
  structure Comma_M204_Table_Lookup =
  struct
    val state = Unsynchronized.ref (NONE: (term * thm * (int -> thm)) option)
  end
\<close>

local_setup \<open>fn lthy =>
  let
    val seeds = Comma_Future_M204_Candidate_Data.classes_seeds ()
    val (leaves, branches) = chop 4716 seeds
    val _ = if length seeds = 6202 andalso
      forall (fn (i, seed) => seed = Comma_CRT_MDD_Arena.Seed_Leaf i)
        (map_index I leaves) andalso
      forall (fn Comma_CRT_MDD_Arena.Seed_Branch _ => true | _ => false) branches
      then () else error "Unexpected M204 candidate table shape"
    val nat = HOLogic.mk_number @{typ nat}
    val nodeT = @{typ "nat comma_crt_mdd_node"}
    val leaf = Const (@{const_name Comma_CRT_MDD_Leaf}, @{typ "nat \<Rightarrow> nat comma_crt_mdd_node"})
    val branch = Const (@{const_name Comma_CRT_MDD_Branch},
      @{typ "nat \<Rightarrow> nat list \<Rightarrow> nat comma_crt_mdd_node"})
    fun make_node (Comma_CRT_MDD_Arena.Seed_Leaf value) = leaf $ nat value
      | make_node (Comma_CRT_MDD_Arena.Seed_Branch (axis, children)) =
          branch $ nat axis $ HOLogic.mk_list @{typ nat} (map nat children)
    val (table, lthy1) = Comma_CRT_Balanced_Table.make
      "comma_m204_candidate_nodes" nodeT (map make_node seeds) lthy
    val _ = Comma_M204_Table_Lookup.state := SOME (#table table, #size table, #lookup table)
    val (_, lthy2) = Local_Theory.note
      ((Binding.name "comma_m204_candidate_nodes_size", []), [#size table]) lthy1
    val selected = [4815,4781,4772,4768,5273,5222,5203,5201,
      6001,5955,5932,5931,6,1653,1]
    val selected_thms = map (fn i => #lookup table i RS @{thm meta_eq_to_obj_eq}) selected
    val (_, lthy3) = Local_Theory.note
      ((Binding.name "comma_m204_candidate_selected_nodes", []), selected_thms) lthy2
    val (_, lthy3a) = Local_Theory.note
      ((Binding.name "comma_m204_candidate_node_zero", []),
       [#lookup table 0 RS @{thm meta_eq_to_obj_eq}]) lthy3
    val (_, lthy3b) = Local_Theory.note
      ((Binding.name "comma_m204_candidate_branch_4768_children", []),
       map (fn i => #lookup table i RS @{thm meta_eq_to_obj_eq})
         [1,11,84,342,47,310,218,121,6]) lthy3a
    val (_, lthy3c) = Local_Theory.note
      ((Binding.name "comma_m204_candidate_root_4815_children", []),
       map (fn i => #lookup table i RS @{thm meta_eq_to_obj_eq}) [4748,4814]) lthy3b
    val (_, lthy3d) = Local_Theory.note
      ((Binding.name "comma_m204_candidate_path_branch_children", []),
       map (fn i => #lookup table i RS @{thm meta_eq_to_obj_eq})
         [4756,4764,4780,4765,4766,4767,4769,4770,4771]) lthy3c
    val roots = HOLogic.mk_list @{typ nat}
      (map nat Comma_Future_M204_Candidate_Data.classes_roots)
    val (_, lthy4) = Local_Theory.define
      ((Binding.name "comma_m204_candidate_roots", NoSyn),
       ((Binding.name "comma_m204_candidate_roots_def", []), roots)) lthy3d
  in lthy4 end\<close>

lemma comma_m204_candidate_nodes_bound: "6001 < length comma_m204_candidate_nodes"
  using comma_m204_candidate_nodes_size by simp

theorem comma_m204_candidate_paths_if_wellformed:
  assumes "comma_crt_mdd_table_wellformed [3,4,7,11] comma_m204_candidate_nodes"
  shows "comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes 10 4815 = Some 6"
    and "comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes 12 5273 = Some 1653"
    and "comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes 12 6001 = Some 1"
  using comma_symbolic_m204_three_path_evaluations[OF assms comma_m204_candidate_nodes_bound
      comma_m204_candidate_selected_nodes] by simp_all

theorem comma_m204_candidate_n2_class_if_wellformed:
  assumes "comma_crt_mdd_table_wellformed [3,4,7,11] comma_m204_candidate_nodes"
  shows "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_N,2,10) = Some 6"
    and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_N,7,12) = Some 1653"
    and "comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (Comma_Z,7,12) = Some 1"
  using comma_symbolic_n2_candidate_class_bindings
    [where nodes=comma_m204_candidate_nodes and roots=comma_m204_candidate_roots]
    comma_m204_candidate_paths_if_wellformed[OF assms]
  by (simp_all add: comma_m204_candidate_roots_def)

ML \<open>
  val checked = @{thms comma_m204_candidate_selected_nodes
    comma_m204_candidate_paths_if_wellformed comma_m204_candidate_n2_class_if_wellformed};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Future candidate lookup used an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
      error "Future candidate lookup contains skipped proofs" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Future candidate lookup excludes retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
