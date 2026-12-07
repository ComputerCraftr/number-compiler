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

end
