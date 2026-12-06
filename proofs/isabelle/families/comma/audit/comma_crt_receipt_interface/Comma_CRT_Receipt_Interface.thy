theory Comma_CRT_Receipt_Interface
  imports Comma_CRT_Summary_Region_Consumption.Comma_CRT_Summary_Region_Consumption
begin

text \<open>Independent source and recurrence slices must be rejoined against
exactly the same named readers and guarded region. Representative coverage
alone does not establish full-clock coverage.\<close>

ML_file "crt_receipt_interface.ML"

local_setup \<open>fn lthy =>
  let
    structure Fixture = Comma_CRT_Published_Reader_Smoke
    val ((control,summary),lthy2) = Fixture.publish lthy
    val ctxt = Local_Theory.target_of lthy2
    val roots = Fixture.roots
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
    val joined = #finish consumer numbered
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "independent CRT source and recurrence slices" [joined]
  in #2 (Local_Theory.note ((Binding.name "comma_crt_receipt_example_region",[]),[joined]) lthy2) end
\<close>

end
