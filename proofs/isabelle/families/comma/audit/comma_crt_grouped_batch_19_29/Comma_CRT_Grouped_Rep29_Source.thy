theory Comma_CRT_Grouped_Rep29_Source
  imports Comma_CRT_Grouped_Batch_90_9.Comma_CRT_Grouped_Batch_90_9_End
begin

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME arena => arena | NONE => error "Missing registered CRT arena")
    val result = Comma_CRT_Arena_Publisher.sources ctxt arena 20000 29
    val _ = if #guards result = [[15,7,127,2047]] andalso length (#proofs result) = 1
      then () else error "Representative 29 source guard changed"
    val _ = writeln ("CRT representative 29 source work=" ^ Int.toString (#used result))
  in #2 (Local_Theory.note ((Binding.name "comma_crt_grouped_rep29_source",[]),#proofs result) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_grouped_rep29_source};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT representative 29 source" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT representative 29 source depends on an oracle or skip";
\<close>
end
