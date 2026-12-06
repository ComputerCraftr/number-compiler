theory Comma_CRT_Physical_Entry_Mux
  imports Comma_CRT_Physical_Upper_Heads.Comma_CRT_Physical_Upper_Heads
    Comma_CRT_Entry_Mux.Comma_CRT_Entry_Mux
begin

text \<open>
These two physical Entry roots use the typed ordered mux receipts at the
receiving join. The chart induction still checks the physical successor and
its complete source receipt on each admitted local guard.
\<close>

local_setup \<open>fn lthy =>
  let
    val context = Local_Theory.target_of lthy
    val select = Comma_CRT_Entry_Mux.receiving (Proof_Context.theory_of context)
    val {selected,...} = Comma_CRT_Physical_Source_Closure.prepare_current select lthy
    val {proofs,publish,symbolic_links} = selected 250 6
      [Comma_CRT_Source_Charts.Entry (6,0,0),Comma_CRT_Source_Charts.Entry (6,0,42),
       Comma_CRT_Source_Charts.Near (6,0,1)]
    val _ = if symbolic_links > 0 then ()
      else error "Physical Entry consumer did not use the checked mux receipts"
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sect6_physical_mux_sources", []),
     proofs) (publish lthy)) end
\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Source_Partition
    val checked = Comma_CRT_Physical_Head_Readout.issue ctxt [(Zero,6),(North,7)]
    val _ = (case Exn.capture (Comma_CRT_Physical_Head_Readout.issue ctxt) [(North,6)] of
      Exn.Exn (ERROR "Physical head lacks its checked source chart") => ()
    | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "Physical Entry mux granted an earlier unchecked head")
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sect6_head_readouts", []),checked) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sect6_physical_mux_sources comma_crt_sect6_head_readouts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical sector-six Entry source and receiving" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Physical Entry source receipts depend on an oracle or skipped proof";
\<close>

end
