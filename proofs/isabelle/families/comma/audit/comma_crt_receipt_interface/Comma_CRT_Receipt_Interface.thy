theory Comma_CRT_Receipt_Interface
  imports Comma_CRT_Summary_Region_Consumption.Comma_CRT_Summary_Region_Consumption
begin

text \<open>Independent source and recurrence slices must be rejoined against
exactly the same named readers and guarded region. Representative coverage
alone does not establish full-clock coverage.\<close>

lemma comma_crt_complete_region_summary:
  assumes coverage: "scope = comma_crt_full_receiving_scope"
    and checked: "comma_crt_summary_region_checked (\<lambda>c y. c \<in> scope y) control summary"
  shows "comma_semantic_summary_checked (comma_graph_summary_height summary)
    (comma_graph_summary_terminal summary)"
  unfolding comma_semantic_summary_checked_def
proof (intro allI impI)
  fix state
  assume admitted: "comma_decade_admitted state"
  have source: "comma_crt_summary_state_region (\<lambda>c y. c \<in> scope y) state"
    using admitted coverage
    by (cases state) (simp add: comma_crt_summary_state_region_def
      comma_crt_full_receiving_scope_def comma_offset_representative_in_list
      comma_summary_clock_of_admitted)
  show "comma_decade_summary_step (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary) state"
    by (rule comma_crt_graph_recurrence_on_region[OF checked source])
qed

ML_file "crt_receipt_interface.ML"

local_setup \<open>fn lthy =>
  let
    val ((control,summary),lthy2) = Comma_CRT_Published_Reader_Smoke.publish lthy
    val ctxt = Local_Theory.target_of lthy2
    val roots = Comma_CRT_Published_Reader_Smoke.roots
    val request = Comma_CRT_Guard_Batch.prepare ctxt control summary roots
    val receipts = #receipts (request 250 40 [68]) @ #receipts (request 250 40 [90])
    val consumer = Comma_CRT_Receipt_Interface.prepare ctxt control summary roots
    val slices = #group consumer receipts
    val numbered = map (fn ({offset,checked,...}: Comma_CRT_Summary_Region_Consumer.checked_root) =>
      (offset,checked)) slices
    fun refuse description action =
      (case Exn.capture action () of Exn.Exn (ERROR _) => ()
        | _ => error ("CRT receipt interface accepted " ^ description))
    val _ = refuse "missing receipt" (fn () => #finish consumer (tl numbered))
    val _ = refuse "duplicate receipt" (fn () => #finish consumer (hd numbered :: numbered))
    val _ = refuse "mismatched receipt" (fn () =>
      #finish consumer [(68,#2 (List.last numbered)),(90,#2 (hd numbered))])
    val _ = refuse "incomplete representative list" (fn () =>
      Comma_CRT_Receipt_Interface.representatives ctxt roots)
    val _ = refuse "incomplete full-clock scope" (fn () => #finish_full consumer numbered)
    val joined = #finish consumer numbered
  in #2 (Local_Theory.note ((Binding.name "comma_crt_receipt_example_region",[]),[joined]) lthy2) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_complete_region_summary comma_crt_receipt_example_region};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "independent CRT source and recurrence slices" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "CRT receipt legacy dependencies" Comma_Proof_Dependency_Audit.symbolic_release_paths checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT receipt depends on an oracle or skipped proof";
\<close>

end
