theory Comma_CRT_Guarded_Head_Issuer
  imports Comma_CRT_Class_Readers.Comma_CRT_Class_Readers
    Comma_CRT_Indexed_Future_Payloads.Comma_CRT_Indexed_Future_Payloads
    Comma_CRT_Full_Head_Compiler.Comma_CRT_Full_Head_Compiler
    Comma_CRT_Ordered_Future_Ports.Comma_CRT_Ordered_Future_Ports
    Comma_CRT_Future_Head_Upper_Zero.Comma_CRT_Future_Head_Upper_Zero
begin

text \<open>The issuer accepts an exact checked dispatcher for one source head;
full-domain publication remains the responsibility of the complete source owner.\<close>

ML_file "crt_guarded_head_issuer.ML"

ML \<open>
  val inputs = @{thms comma_crt_indexed_future_payload_rows
    comma_crt_registered_head_reader_on_row comma_crt_guarded_row_replace_selector
    comma_crt_guarded_row_binding comma_crt_z8_source_outcome};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "guarded head issuer source and output contracts" inputs;
  val _ = if null (Thm_Deps.all_oracles inputs) andalso
      not (Thm_Deps.has_skip_proof inputs) then ()
    else error "Guarded head issuer contracts depend on an oracle or skip";
\<close>

end
