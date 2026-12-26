theory Comma_CRT_Physical_Refinement
  imports Comma_CRT_Source_Indexed_Bridge.Comma_CRT_Source_Indexed_Bridge
begin

text \<open>Successive relations distinguish physical states by their actual
source output and by their complete, ordered semantic children. This is a
descending approximation; it does not assume an indexed class or a row
binding, and it does not yet certify a stopping bound or the live bit.\<close>

definition comma_crt_physical_label where
  "comma_crt_physical_label summary q =
    comma_future_reader_output_at
      (comma_crt_source_output_reader summary comma_crt_checked_head_controls) q"

primrec comma_crt_physical_refinement where
  "comma_crt_physical_refinement summary 0 =
    {(q,r). comma_boundary_valid q \<and> comma_boundary_valid r \<and>
      comma_crt_physical_label summary q = comma_crt_physical_label summary r}"
| "comma_crt_physical_refinement summary (Suc n) =
    {(q,r) \<in> comma_crt_physical_refinement summary n.
      list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
        (comma_semantic_total_children q) (comma_semantic_total_children r)}"

lemma comma_crt_physical_refinement_descends:
  "comma_crt_physical_refinement summary (Suc n) \<subseteq>
    comma_crt_physical_refinement summary n"
  by auto

lemma comma_crt_physical_refinement_valid:
  assumes "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_boundary_valid q" "comma_boundary_valid r"
  using assms
  by (induction n) auto

lemma comma_crt_physical_refinement_label:
  assumes "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_crt_physical_label summary q = comma_crt_physical_label summary r"
  using assms by (induction n) auto

lemma comma_crt_physical_refinement_stable_ordered:
  assumes stable: "comma_crt_physical_refinement summary (Suc n) =
      comma_crt_physical_refinement summary n"
    and member: "(q,r) \<in> comma_crt_physical_refinement summary n"
  shows "comma_crt_physical_label summary q = comma_crt_physical_label summary r"
    "list_all2 (\<lambda>q r. (q,r) \<in> comma_crt_physical_refinement summary n)
      (comma_semantic_total_children q) (comma_semantic_total_children r)"
  using comma_crt_physical_refinement_label[OF member] stable member by auto

ML \<open>
  val checked = @{thms comma_crt_physical_refinement_descends
    comma_crt_physical_refinement_valid comma_crt_physical_refinement_label
    comma_crt_physical_refinement_stable_ordered};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical source refinement" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical source refinement";
\<close>

end
