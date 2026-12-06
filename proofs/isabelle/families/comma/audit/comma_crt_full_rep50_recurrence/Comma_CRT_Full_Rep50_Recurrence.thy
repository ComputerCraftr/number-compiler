theory Comma_CRT_Full_Rep50_Recurrence
  imports Comma_CRT_Full_Rep50_Source.Comma_CRT_Full_Rep50_Source
begin

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME arena => arena | NONE => error "Missing registered CRT arena")
    val result = Comma_CRT_Arena_Publisher.recurrences ctxt arena 20000 50
    val _ = if #guards result = [[15,7,127,2047]] andalso length (#proofs result) = 1
      then () else error "Representative 50 recurrence guard changed"
    val _ = writeln ("CRT representative 50 recurrence work=" ^ Int.toString (#used result))
  in #2 (Local_Theory.note ((Binding.name "comma_crt_full_rep50_recurrence",[]),#proofs result) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_full_rep50_recurrence};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT representative 50 recurrence" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT representative 50 recurrence depends on an oracle or skip";
\<close>
end
