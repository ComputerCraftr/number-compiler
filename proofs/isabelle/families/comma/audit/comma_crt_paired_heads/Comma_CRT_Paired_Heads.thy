theory Comma_CRT_Paired_Heads
  imports Comma_CRT_Known_Full_Heads.Comma_CRT_Known_Full_Heads
begin

text \<open>Both sides must use the same indexed rows, class dispatcher and
physical output reader. The phase is universally quantified on each side.
The guarded compiler checks the shifted ordered children before this join.\<close>

lemma comma_crt_paired_head_binding:
  assumes north: "\<And>p. comma_future_head_row_binding rows read_class output (Comma_N,d,p)"
    and zero: "\<And>p. comma_future_head_row_binding rows read_class output (Comma_Z,d,p)"
  shows "comma_future_head_row_binding rows read_class output (kind,d,phase)"
  by (cases kind) (rule north, rule zero)

local_setup \<open>
  let
    open Comma_CRT_N7_Full_Head
    fun issue_pair d =
      issue_head Source.North d ("n" ^ string_of_int d) #>
      issue_head Source.Zero d ("z" ^ string_of_int d)
  in issue_pair 6 end
\<close>

lemmas comma_crt_six_binding = comma_crt_paired_head_binding
  [OF comma_crt_n6_full_head_binding comma_crt_z6_full_head_binding]

ML \<open>
  val checked = @{thms comma_crt_six_binding
    comma_crt_n6_source_output_projection comma_crt_z6_source_output_projection
    comma_crt_n6_changed_receipts_refused comma_crt_z6_changed_receipts_refused};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "paired physical head binding" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Paired binding depends on an oracle or skipped proof";
\<close>
end
