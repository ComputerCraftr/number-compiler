theory Comma_CRT_Physical_Upper_Heads
  imports Comma_CRT_Physical_Source_Sector_7.Comma_CRT_Physical_Source_Sector_7
begin

text \<open>The high boundary heads consume the checked chart receipts under
their complete source guard. The boundary initialization is independently
checked against the requested kind and digit.\<close>

ML_file "crt_physical_head_readout.ML"

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Source_Partition
    val checked = Comma_CRT_Physical_Head_Readout.issue ctxt
      [(North,8),(North,9),(Zero,7),(Zero,8),(Zero,9)]
    val _ = (case Exn.capture (Comma_CRT_Physical_Head_Readout.issue ctxt) [(North,7)] of
      Exn.Exn (ERROR "Physical head lacks its checked source chart") => ()
    | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "Physical readout accepted an unproved earlier sector")
  in #2 (Local_Theory.note
    ((Binding.name "comma_crt_physical_upper_head_readouts",[]),checked) lthy)
  end
\<close>

ML \<open>
  val checked = @{thms comma_crt_physical_upper_head_readouts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "checked physical upper-head readouts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Physical head readout used an oracle or skipped proof";
\<close>

end
