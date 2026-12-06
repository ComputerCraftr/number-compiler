theory Comma_CRT_Class_Readers
  imports Comma_CRT_Source_Head_Projection.Comma_CRT_Source_Head_Projection
begin

text \<open>
One selector arena supplies both the initial class and the ordered receiving
classes. Dispatch authenticates the physical head coordinates and the type of
each reader. Only a separate guarded row receipt can equate its selected class
with a physical response and both successor ports.
\<close>

type_synonym comma_crt_head_classes =
  "((comma_boundary_kind \<times> nat) \<times>
    (comma_summary_clock \<Rightarrow> nat option)) list"

ML_file "crt_class_readers.ML"
local_setup \<open>Comma_CRT_Class_Readers.issue\<close>

ML \<open>
  val checked = @{thms comma_crt_class_head_dispatch};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "registered Future class head dispatch" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Future class dispatch depends on an oracle or skipped proof";
\<close>

end
