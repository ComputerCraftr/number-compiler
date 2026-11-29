theory Comma_Symbolic_Boundary_Receiver
  imports Comma_Symbolic_Full_Source_Levels.Comma_Symbolic_Full_Source_Levels
    Comma_Symbolic_Boundary_Actions.Comma_Symbolic_Boundary_Actions
begin

lemma comma_sparse_full_receiver_exact:
  assumes seed: "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_source_levels 0)"
  shows "comma_guarded_rows_exact
    (comma_sparse_receive (comma_sparse_levels k seeds) cid) (comma_guarded_source_action k cid)"
proof -
  have levels: "list_all2 comma_guarded_phase_equiv (comma_sparse_levels k seeds) (comma_guarded_source_levels k)"
    by (rule comma_full_levels_equiv[OF seed])
  have length: "length (comma_sparse_levels k seeds) = 46"
    using levels by (simp add: list_all2_lengthD comma_guarded_source_level_size)
  show ?thesis
  proof (cases "cid < 46")
    case True
    have receive: "comma_sparse_receive (comma_sparse_levels k seeds) cid = comma_sparse_levels k seeds ! cid"
      using length True by (simp add: comma_sparse_receive_def)
    show ?thesis unfolding receive comma_guarded_rows_exact_def
      by (intro allI impI; rule comma_full_levels_select[OF seed True])
  next
    case False
    have receive: "comma_sparse_receive (comma_sparse_levels k seeds) cid = comma_guarded_invalid_rows"
      using length False by (simp add: comma_sparse_receive_def)
    have action: "comma_guarded_source_action k cid = (\<lambda>_. Comma_Guarded_Invalid)"
      by (rule ext; cases k; simp add: False)
    show ?thesis unfolding receive action by (rule comma_guarded_invalid_rows_exact)
  qed
qed

theorem comma_boundary_sparse_stop_exact:
  assumes digit: "2 \<le> a" "a \<le> 9"
    and binding: "comma_semantic_port_program_of_source (comma_finite_initial (kind,a,0)) = Some program"
    and raw: "comma_guarded_round_rows program 0 (mask 924) = first_round"
    and seed: "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_source_levels 0)"
    and levels: "comma_sparse_levels k seeds = receiver_rows"
  shows "comma_guarded_rows_exact
    (comma_sparse_compact (comma_guarded_decade_join 1
      (map (\<lambda>(support,outcome). (support,comma_guarded_boundary_atom outcome)) first_round)
      (comma_sparse_receive receiver_rows)))
    (\<lambda>p. comma_symbolic_boundary_action k (kind,a,p))"
proof -
  have receive: "comma_guarded_rows_exact
      (comma_sparse_receive receiver_rows cid) (comma_guarded_source_action k cid)" for cid
    using comma_sparse_full_receiver_exact[OF seed, of k cid] by (simp only: levels)
  let ?joined = "comma_guarded_decade_join 1
    (map (\<lambda>(support,outcome). (support,comma_guarded_boundary_atom outcome)) first_round)
    (comma_sparse_receive receiver_rows)"
  have joined: "comma_guarded_rows_exact ?joined (\<lambda>p. comma_symbolic_boundary_action k (kind,a,p))"
    by (rule comma_symbolic_boundary_action_rows[OF digit binding raw receive])
  have exact: "comma_guarded_phase_equiv (comma_sparse_compact ?joined) ?joined"
    by (rule comma_sparse_compact_equiv)
  show ?thesis
    unfolding comma_guarded_rows_exact_def
  proof (intro allI impI)
    fix phase :: nat and out :: comma_guarded_decade
    assume phase: "phase < 924"
    note compact_point = exact[unfolded comma_guarded_phase_equiv_def,
      rule_format, where phase=phase and out=out, OF phase]
    note joined_point = joined[unfolded comma_guarded_rows_exact_def,
      rule_format, where phase=phase and out=out, OF phase]
    show "(\<exists>g. (g,out) \<in> set (comma_sparse_compact ?joined) \<and> bit g phase) =
        (out = comma_symbolic_boundary_action k (kind,a,phase))"
      by (rule trans[OF compact_point joined_point])
  qed
qed

ML \<open>
  val checked = @{thms comma_sparse_full_receiver_exact comma_boundary_sparse_stop_exact};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Typed boundary receiver" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Typed boundary receiver"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
