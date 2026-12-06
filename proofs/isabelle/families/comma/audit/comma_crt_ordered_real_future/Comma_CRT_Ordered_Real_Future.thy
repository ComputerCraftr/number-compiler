theory Comma_CRT_Ordered_Real_Future
  imports Comma_CRT_Real_Heads_Source.Comma_CRT_Real_Heads_Source
    Comma_CRT_Ordered_Future_Ports.Comma_CRT_Ordered_Future_Ports
begin

text \<open>The same N3 current label has two genuinely different ordered
future classes at phases 10 and 25. This fixture consumes the already-decoded
typed proposal and checks both port positions under their exact singleton
clock guards. Source-to-clock authority remains in the source adapter.
\<close>

ML_file "crt_ordered_real_future.ML"

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val proposal = #proposal (Comma_CRT_Real_Head_Inputs.require thy)
    val (proofs,crossed) = Comma_CRT_Ordered_Real_Future.run ctxt proposal
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "real ordered future slots" (proofs @ crossed)
    val _ = if null (Thm_Deps.all_oracles (proofs @ crossed)) andalso
        not (Thm_Deps.has_skip_proof (proofs @ crossed)) then ()
      else error "Real ordered future slots depend on an oracle or skipped proof"
    val (_,updated) = Local_Theory.note
      ((Binding.name "comma_crt_ordered_real_future_slots",[]),proofs) lthy
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_ordered_n3_crossed_57",[]),crossed) updated) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_ordered_real_future_slots comma_crt_ordered_n3_crossed_57};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "real ordered future slots" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Real ordered future slots depend on an oracle or skipped proof";
\<close>

end
