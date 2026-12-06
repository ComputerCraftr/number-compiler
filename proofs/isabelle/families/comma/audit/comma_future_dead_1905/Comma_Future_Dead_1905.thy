theory Comma_Future_Dead_1905
  imports Comma_Future_Dead_Issuer.Comma_Future_Dead_Issuer
begin

text \<open>The checked subgraph is a proposal scope; physical source admission is separate.\<close>

ML_file "crt_future_dead_1905.ML"
local_setup \<open>Comma_Future_Dead_1905.issue\<close>

ML \<open>
  val checked = @{thms comma_future_dead_1905 comma_future_dead_scoped_1905};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "bounded dead 1905" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Dead-class 1905 depends on an oracle or skipped proof";
\<close>
end
