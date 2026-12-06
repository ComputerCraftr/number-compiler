theory Comma_CRT_Grouped_Rep80_Recurrence
  imports Comma_CRT_Full_Rep70_Slice.Comma_CRT_Full_Rep70_Slice
begin

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME arena => arena | NONE => error "Missing registered CRT arena")
    val result = Comma_CRT_Arena_Publisher.recurrences ctxt arena 20000 80
    val _ = if #guards result = [[15,7,127,2047]] andalso length (#proofs result) = 1
      then () else error "Representative 80 recurrence guard changed"
    val _ = writeln ("CRT representative 80 recurrence work=" ^ Int.toString (#used result))
  in #2 (Local_Theory.note ((Binding.name "comma_crt_grouped_rep80_recurrence",[]),#proofs result) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_grouped_rep80_recurrence};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT representative 80 recurrence" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT representative 80 recurrence depends on an oracle or skip";
\<close>
end
