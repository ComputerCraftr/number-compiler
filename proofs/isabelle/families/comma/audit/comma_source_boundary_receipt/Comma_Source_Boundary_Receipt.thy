theory Comma_Source_Boundary_Receipt
  imports Comma_Return_Path.Comma_Return_Path
    Comma_Entry_Arithmetic.Comma_Entry_Arithmetic
begin

named_theorems comma_completed_boundary_semantics
  "Closed source-issued semantic boundary results available before discovery"

lemma comma_source_boundary_receipt:
  assumes "comma_boundary_summary_semantics q outcome"
  shows "comma_semantic_macro_defined q" "comma_semantic_total_macro q=outcome"
  using assms comma_semantic_total_macro_agrees
  by (auto simp: comma_semantic_macro_defined_def)

ML_file "source_boundary_receipt.ML"

ML \<open>
  val checked = @{thms comma_source_boundary_receipt};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Source boundary receipt depends on an untrusted proof";
\<close>

end
