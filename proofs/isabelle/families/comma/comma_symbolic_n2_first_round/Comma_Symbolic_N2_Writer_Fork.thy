theory Comma_Symbolic_N2_Writer_Fork
  imports Comma_Symbolic_N2_Writer_Seams
begin

text \<open>Both ordered physical edges are available to a later certified
Future selection. This theorem does not decide which edge is live.\<close>

lemma comma_symbolic_n2_fork_physical_edges:
  "comma_child 6999999999963 6999999999999"
  "comma_child 6999999999963 7000000000000"
proof -
  show "comma_child 6999999999963 6999999999999"
    unfolding comma_child_def
    apply (rule exI[where x=6])
    apply (rule exI[where x=12])
    by (tactic \<open>Comma_N2_Packet.scope "writer" 13 (simp_tac
      (@{context} |> Simplifier.add_simps @{thms comma_sector_def}) 1)\<close>)
  show "comma_child 6999999999963 7000000000000"
    unfolding comma_child_def
    apply (rule exI[where x=7])
    apply (rule exI[where x=12])
    by (tactic \<open>Comma_N2_Packet.scope "writer" 14 (simp_tac
      (@{context} |> Simplifier.add_simps @{thms comma_sector_def}) 1)\<close>)
qed

theorem comma_symbolic_n2_writer_fork_cut_exact:
  assumes bound: "j \<le> 143298005692"
  shows "comma_literal_path j 19999999999 (comma_symbolic_n2_writer_point j) \<and>
    comma_literal_path (Suc (143298005692-j)) (comma_symbolic_n2_writer_point j) 6999999999999 \<and>
    comma_literal_path (Suc (143298005692-j)) (comma_symbolic_n2_writer_point j) 7000000000000 \<and>
    comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
proof -
  note cut = comma_symbolic_n2_writer_cut_exact[OF bound]
  have near: "comma_literal_path (Suc (143298005692-j))
      (comma_symbolic_n2_writer_point j) 6999999999999"
    by (rule comma_literal_path_snoc[OF conjunct2[OF cut] comma_symbolic_n2_fork_physical_edges(1)])
  have zero: "comma_literal_path (Suc (143298005692-j))
      (comma_symbolic_n2_writer_point j) 7000000000000"
    by (rule comma_literal_path_snoc[OF conjunct2[OF cut] comma_symbolic_n2_fork_physical_edges(2)])
  show ?thesis using cut near zero comma_symbolic_n2_to_first_fork by blast
qed

ML \<open>
  val checked = @{thms comma_symbolic_n2_fork_physical_edges comma_symbolic_n2_writer_fork_cut_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 writer fork cuts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 writer fork";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 writer fork proof" else ();
\<close>

end
