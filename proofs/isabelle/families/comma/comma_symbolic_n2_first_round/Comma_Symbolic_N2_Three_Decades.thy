theory Comma_Symbolic_N2_Three_Decades
  imports Comma_Symbolic_N2_First_Crossing Comma_Symbolic_N2_Phase11_Round
    Comma_Symbolic_N2_Phase12_Round
begin

theorem comma_symbolic_n2_to_first_fork:
  "comma_literal_path 143298005692 19999999999 6999999999963 \<and>
   comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
proof -
  have exp10: "5 \<le> (10::nat)" by simp
  have exp11: "5 \<le> (11::nat)" by simp
  have exp12: "5 \<le> (12::nat)" by simp
  have admitted10: "comma_round_admitted (comma_finite_initial (Comma_N,2,10))"
    by (simp add: comma_finite_initial_def)
  have admitted11: "comma_round_admitted (Comma_Entry 1 0 19)" by simp
  have admitted12: "comma_round_admitted (Comma_Entry 1 0 70)" by simp
  note physical10 = comma_symbolic_round_receipt_physical[OF exp10 admitted10]
  note physical11 = comma_symbolic_round_receipt_physical[OF exp11 admitted11]
  note physical12 = comma_symbolic_round_receipt_physical[OF exp12 admitted12]
  note fork_order = comma_symbolic_round_fork_order
    [OF exp12 admitted12 comma_symbolic_n2_phase12_round_from_1]
  have first: "comma_literal_path 1493080993 19999999999 100000000019"
    using physical10 comma_symbolic_n2_first_crossing
    by (tactic \<open>Comma_N2_Packet.scope "future" 10 (Method.insert_tac @{context} facts 1 THEN asm_full_simp_tac
      (@{context} |> Simplifier.add_simps @{thms comma_finite_initial_def comma_chart_value_def}) 1)\<close>)
  have second: "comma_literal_path 18626030324 100000000019 1000000000070"
    using physical11 comma_symbolic_n2_phase11_round_from_1
    by (tactic \<open>Comma_N2_Packet.scope "future" 11 (Method.insert_tac @{context} facts 1 THEN asm_full_simp_tac
      (@{context} |> Simplifier.add_simps @{thms comma_chart_value_def}) 1)\<close>)
  have third: "comma_literal_path 123178894375 1000000000070 6999999999963"
    using physical12 comma_symbolic_n2_phase12_round_from_1
    by (tactic \<open>Comma_N2_Packet.scope "future" 12 (Method.insert_tac @{context} facts 1 THEN asm_full_simp_tac
      (@{context} |> Simplifier.add_simps @{thms comma_chart_value_def}) 1)\<close>)
  have path: "comma_literal_path 143298005692 19999999999 6999999999963"
    using comma_literal_path_append[OF comma_literal_path_append[OF first second] third] by simp
  have children: "comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
    using fork_order
    by (tactic \<open>Comma_N2_Packet.scope "future" 13 (Method.insert_tac @{context} facts 1 THEN asm_full_simp_tac
      (@{context} |> Simplifier.add_simps @{thms comma_chart_value_def comma_near_boundary_def
        comma_zero_boundary_def}) 1)\<close>)
  show ?thesis using path children by simp
qed

ML \<open>
  val checked = @{thms comma_symbolic_n2_to_first_fork};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 first fork"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 fork";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 fork" else ();
\<close>

end
