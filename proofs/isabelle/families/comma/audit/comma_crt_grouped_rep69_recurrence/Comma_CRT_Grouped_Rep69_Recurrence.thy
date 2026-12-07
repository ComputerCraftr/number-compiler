theory Comma_CRT_Grouped_Rep69_Recurrence
  imports Comma_CRT_Grouped_Batch_39_49.Comma_CRT_Grouped_Batch_39_49_End
begin

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME arena => arena | NONE => error "Missing registered CRT arena")
    val _ = Comma_Proof_Profile.report "representative=69 stage=recurrence_begin"
    val result = Comma_CRT_Arena_Publisher.recurrences ctxt arena 20000 69
    val _ = if #guards result = [[15,7,127,2047]] andalso length (#proofs result) = 1
      then () else error "Representative 69 recurrence guard changed"
    val _ = writeln ("CRT representative 69 recurrence work=" ^ Int.toString (#used result))
    val [proof] = #proofs result
    val _ = if null (Thm.hyps_of proof) then () else error "Unclosed CRT recurrence"
    val _ = if Comma_Proof_Profile.enabled () then
      let
        val digest = Thm.prop_of proof |> Term_XML.Encode.term_raw |> YXML.string_of_body
          |> SHA256.digest |> Message_Digest.rep
      in Comma_Proof_Profile.report ("representative=69 stage=recurrence_bound" ^
        " obligations=" ^ Int.toString (#used result) ^ " proposition_sha256=" ^ digest) end
      else ()
  in #2 (Local_Theory.note ((Binding.name "comma_crt_grouped_rep69_recurrence",[]),#proofs result) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_grouped_rep69_recurrence};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT representative 69 recurrence" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT representative 69 recurrence depends on an oracle or skip";
\<close>
end
