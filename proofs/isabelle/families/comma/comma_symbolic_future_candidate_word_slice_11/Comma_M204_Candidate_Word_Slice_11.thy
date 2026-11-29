theory Comma_M204_Candidate_Word_Slice_11
  imports Comma_Symbolic_Future_Candidate_Word_Slice_10.Comma_M204_Candidate_Word_Slice_10
begin

text \<open>Bounded untrusted-proposal slice. Each transition is checked
against the existing graph; joining this slice to its neighbors requires exact
kernel-checked intermediate word-state equality.\<close>

ML \<open>tracing "M204 word slice 11: bounded proof start"\<close>
local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val (receipts, _, _) = Comma_M204_Word_Blocks.issue_slice ctxt 528 23
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_m204_candidate_word_slice_11_receipts", []), receipts) lthy
  in lthy' end\<close>
ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 candidate word slice 11" @{thms comma_m204_candidate_word_slice_11_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "M204 candidate word slice excludes retired authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] @{thms comma_m204_candidate_word_slice_11_receipts};
\<close>
ML \<open>tracing "M204 word slice 11: bounded proof complete"\<close>

end
