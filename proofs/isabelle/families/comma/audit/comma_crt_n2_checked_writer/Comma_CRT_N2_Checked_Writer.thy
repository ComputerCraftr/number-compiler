theory Comma_CRT_N2_Checked_Writer
  imports Comma_CRT_Complete_Source_Outputs.Comma_CRT_Complete_Source_Outputs
    Comma_Symbolic_N2_First_Round.Comma_Symbolic_N2_Writer_Fork
begin

text \<open>At the source-20 initial fork, the complete output dispatch reads
the same ordered fork as the independently checked writer. The dispatch
counts decade crossings. The writer gives the physical elapsed path and
both ordered children, without deciding which child survives.\<close>

ML_file "crt_n2_checked_writer.ML"
local_setup \<open>Comma_CRT_N2_Checked_Writer.issue\<close>

corollary comma_crt_n2_checked_writer_cut:
  assumes bound: "j \<le> 143298005692"
  shows "comma_literal_path j
      (comma_chart_value 10 (comma_finite_initial (Comma_N,2,10)))
      (comma_symbolic_n2_writer_point j) \<and>
    comma_literal_path (Suc (143298005692-j)) (comma_symbolic_n2_writer_point j)
      6999999999999 \<and>
    comma_literal_path (Suc (143298005692-j)) (comma_symbolic_n2_writer_point j)
      7000000000000 \<and>
    comma_large_children 6 12 6999999999963 = [6999999999999,7000000000000]"
  using comma_symbolic_n2_writer_fork_cut_exact[OF bound]
  by (simp add: comma_chart_value_def comma_finite_initial_def)

lemmas comma_crt_n2_checked_source_writer =
  conjI[OF comma_crt_n2_phase10_source_output comma_crt_n2_checked_writer_cut]

ML \<open>
  val checked = @{thms comma_crt_n2_phase10_source_output comma_crt_n2_checked_source_writer};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "initial fork output and writer"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Initial fork output and writer uses an oracle or skipped proof";
\<close>

end
