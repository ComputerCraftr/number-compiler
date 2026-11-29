theory Comma_Symbolic_Future_Class
  imports Comma_Symbolic_N2_First_Round.Comma_Symbolic_N2_Three_Decades
    Comma_CRT_MDD.Comma_CRT_MDD
begin

lemma comma_symbolic_future_mdd_wellformed_list:
  "comma_crt_mdd_table_wellformed radices nodes \<longleftrightarrow>
    list_all (comma_crt_mdd_node_ordered radices nodes) [0..<length nodes]"
  by (auto simp: comma_crt_mdd_table_wellformed_def list_all_iff)

text \<open>The class map is an untrusted proposal until its source correspondence
and graph closure are established. Keep malformed MDDs explicit as None.\<close>

definition comma_symbolic_future_class ::
  "nat comma_crt_mdd_node list \<Rightarrow> nat list \<Rightarrow> comma_boundary_state \<Rightarrow> nat option" where
  "comma_symbolic_future_class nodes roots q =
    (case q of (kind,a,phase) \<Rightarrow>
      if 2 \<le> a \<and> a \<le> 9 \<and> length roots = 16 then
        comma_crt_mdd_eval_phase [3,4,7,11] nodes phase
          (roots ! (case kind of Comma_N \<Rightarrow> a-2 | Comma_Z \<Rightarrow> 8+(a-2)))
      else None)"

text \<open>These are conditional lookup bindings, not a certification that
the proposed classes model physical source transitions. The three MDD
evaluation premises must themselves be kernel proved against the candidate
table, and global source-to-class correspondence remains separate.\<close>

theorem comma_symbolic_n2_candidate_class_bindings:
  assumes roots: "length roots = 16" "roots ! 0 = 4815" "roots ! 5 = 5273" "roots ! 13 = 6001"
    and north2: "comma_crt_mdd_eval_phase [3,4,7,11] nodes 10 4815 = Some 6"
    and north7: "comma_crt_mdd_eval_phase [3,4,7,11] nodes 12 5273 = Some 1653"
    and zero7: "comma_crt_mdd_eval_phase [3,4,7,11] nodes 12 6001 = Some 1"
  shows "comma_symbolic_future_class nodes roots (Comma_N,2,10) = Some 6"
    and "comma_symbolic_future_class nodes roots (Comma_N,7,12) = Some 1653"
    and "comma_symbolic_future_class nodes roots (Comma_Z,7,12) = Some 1"
    and "comma_literal_path 143298005692 19999999999 6999999999963 \<and>
      comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
  using roots north2 north7 zero7 comma_symbolic_n2_to_first_fork
  by (simp_all add: comma_symbolic_future_class_def)

text \<open>The individual node premises are exact selected-path bindings into the
candidate table. They and wellformedness remain explicit until the complete
candidate table is constructed and checked.\<close>

theorem comma_symbolic_m204_three_path_evaluations:
  assumes wf: "comma_crt_mdd_table_wellformed [3,4,7,11] nodes"
    and bound: "6001 < length nodes"
    and b4815: "nodes ! 4815 = Comma_CRT_MDD_Branch 0 [4748,4781,4814]"
    and b4781: "nodes ! 4781 = Comma_CRT_MDD_Branch 1 [4756,4764,4772,4780]"
    and b4772: "nodes ! 4772 = Comma_CRT_MDD_Branch 2 [4765,4766,4767,4768,4769,4770,4771]"
    and b4768: "nodes ! 4768 = Comma_CRT_MDD_Branch 3 [1,11,84,342,1,1,47,310,218,121,6]"
    and b5273: "nodes ! 5273 = Comma_CRT_MDD_Branch 0 [5222,5255,5272]"
    and b5222: "nodes ! 5222 = Comma_CRT_MDD_Branch 1 [5203,5209,5216,5221]"
    and b5203: "nodes ! 5203 = Comma_CRT_MDD_Branch 2 [1,5198,5199,5200,1,5201,5202]"
    and b5201: "nodes ! 5201 = Comma_CRT_MDD_Branch 3 [1,1653,1821,1,31,1866,1800,1734,9,1842,1]"
    and b6001: "nodes ! 6001 = Comma_CRT_MDD_Branch 0 [5955,5986,6000]"
    and b5955: "nodes ! 5955 = Comma_CRT_MDD_Branch 1 [5932,5940,5946,5954]"
    and b5932: "nodes ! 5932 = Comma_CRT_MDD_Branch 2 [5926,5927,5928,5929,5930,5931,1]"
    and b5931: "nodes ! 5931 = Comma_CRT_MDD_Branch 3 [3973,1,4071,4013,1,1,2,31,3933,1109,4034]"
    and l6: "nodes ! 6 = Comma_CRT_MDD_Leaf 6"
    and l1653: "nodes ! 1653 = Comma_CRT_MDD_Leaf 1653"
    and l1: "nodes ! 1 = Comma_CRT_MDD_Leaf 1"
  shows "comma_crt_mdd_eval_phase [3,4,7,11] nodes 10 4815 = Some 6"
    and "comma_crt_mdd_eval_phase [3,4,7,11] nodes 12 5273 = Some 1653"
    and "comma_crt_mdd_eval_phase [3,4,7,11] nodes 12 6001 = Some 1"
proof -
  have r4815: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 4815 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 4781"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b4815, where coordinate="\<lambda>_. 10"] bound by (simp; arith)
  have r4781: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 4781 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 4772"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b4781, where coordinate="\<lambda>_. 10"] bound by (simp; arith)
  have r4772: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 4772 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 4768"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b4772, where coordinate="\<lambda>_. 10"] bound by (simp; arith)
  have r4768: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 4768 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 6"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b4768, where coordinate="\<lambda>_. 10"] bound by (simp; arith)
  have v4815: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 10) 6 = Some 6"
    by (rule comma_crt_mdd_eval_raw_leaf[OF _ l6]) (use bound in arith)
  show "comma_crt_mdd_eval_phase [3,4,7,11] nodes 10 4815 = Some 6"
    using r4815 r4781 r4772 r4768 v4815 wf by (simp add: comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def)
  have r5273: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5273 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5222"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b5273, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have r5222: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5222 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5203"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b5222, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have r5203: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5203 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5201"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b5203, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have r5201: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5201 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 1653"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b5201, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have v5273: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 1653 = Some 1653"
    by (rule comma_crt_mdd_eval_raw_leaf[OF _ l1653]) (use bound in arith)
  show "comma_crt_mdd_eval_phase [3,4,7,11] nodes 12 5273 = Some 1653"
    using r5273 r5222 r5203 r5201 v5273 wf by (simp add: comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def)
  have r6001: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 6001 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5955"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b6001, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have r5955: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5955 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5932"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b5955, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have r5932: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5932 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5931"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b5932, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have r5931: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 5931 =
      comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 1"
    using comma_crt_mdd_eval_raw_branch_selected[OF wf _ b5931, where coordinate="\<lambda>_. 12"] bound by (simp; arith)
  have v6001: "comma_crt_mdd_eval_raw [3,4,7,11] nodes (\<lambda>_. 12) 1 = Some 1"
    by (rule comma_crt_mdd_eval_raw_leaf[OF _ l1]) (use bound in arith)
  show "comma_crt_mdd_eval_phase [3,4,7,11] nodes 12 6001 = Some 1"
    using r6001 r5955 r5932 r5931 v6001 wf by (simp add: comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def)
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Selected symbolic Future class paths"
    @{thms comma_symbolic_n2_candidate_class_bindings comma_symbolic_m204_three_path_evaluations};
\<close>

end
