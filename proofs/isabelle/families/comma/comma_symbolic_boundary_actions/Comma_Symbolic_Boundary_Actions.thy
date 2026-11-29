theory Comma_Symbolic_Boundary_Actions
  imports Comma_Symbolic_Boundary_Round_Guards.Comma_Symbolic_Boundary_Round_Guards
begin

unbundle bit_operations_syntax

definition comma_symbolic_boundary_action ::
    "nat \<Rightarrow> comma_boundary_state \<Rightarrow> comma_guarded_decade" where
  "comma_symbolic_boundary_action k q =
    comma_guarded_boundary_stop k (snd (snd q))
      (comma_decisive_endpoint_round (snd (snd q)) (comma_finite_initial q))"

lemma comma_symbolic_boundary_action_receipt:
  fixes q :: comma_boundary_state
  assumes "snd (snd q) = p mod 924"
  shows "comma_symbolic_boundary_action k q = comma_guarded_boundary_stop k (snd (snd q))
    (snd (snd (comma_symbolic_round_receipt p (comma_finite_initial q))))"
  by (simp only: comma_symbolic_boundary_action_def comma_symbolic_round_receipt_control assms[symmetric])

text \<open>Checked source families publish one literal guarded row. The
boundary chart and the receiving dyadic action fix its exact stop on every
phase in that family, independently of any graph class assigned to the source.\<close>

theorem comma_symbolic_boundary_action_rows:
  assumes digit: "2 \<le> a" "a \<le> 9"
    and binding: "comma_semantic_port_program_of_source (comma_finite_initial (kind,a,0)) = Some program"
    and raw: "comma_guarded_round_rows program 0 (mask 924) = first_round"
    and right: "\<And>cid. comma_guarded_rows_exact (receivers cid) (comma_guarded_source_action k cid)"
  shows "comma_guarded_rows_exact
    (comma_guarded_decade_join 1
      (map (\<lambda>(support,outcome). (support,comma_guarded_boundary_atom outcome)) first_round) receivers)
    (\<lambda>r. comma_symbolic_boundary_action k (kind,a,r))"
proof -
  let ?round = "\<lambda>r. comma_decisive_endpoint_round r (comma_finite_initial (kind,a,r))"
  have raw_exact: "(\<exists>support. (support,outcome) \<in> set first_round \<and> bit support r) =
    (outcome = ?round r)" if phase: "r < 924" for r outcome
  proof -
    have valid: "comma_boundary_valid (kind,a,r)"
      using digit phase by (simp add: comma_boundary_valid_def)
    have inlet: "comma_semantic_port_program_of_source (comma_finite_initial (kind,a,r)) = Some program"
      using binding by (simp add: comma_finite_initial_def)
    have r: "r mod 924 = r" using phase by simp
    have phase_exact: "snd (snd (kind,a,r)) = r mod 924" using r by simp
    have receipt: "snd (snd (comma_symbolic_round_receipt r (comma_finite_initial (kind,a,r)))) = ?round r"
      by (simp only: comma_symbolic_round_receipt_control r)
    show ?thesis
      using comma_boundary_guarded_round_exact[OF valid inlet phase_exact, of outcome]
      by (simp only: raw snd_conv receipt)
  qed
  show ?thesis
    using comma_boundary_guarded_stop_rows_exact[OF raw_exact right]
    by (simp only: comma_symbolic_boundary_action_def snd_conv)
qed

ML \<open>
  val checked = @{thms comma_symbolic_boundary_action_receipt comma_symbolic_boundary_action_rows};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source boundary phase rows" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source boundary actions"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
