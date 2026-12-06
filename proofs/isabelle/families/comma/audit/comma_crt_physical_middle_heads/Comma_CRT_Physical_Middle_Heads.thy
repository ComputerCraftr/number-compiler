theory Comma_CRT_Physical_Middle_Heads
  imports Comma_CRT_Physical_Entry_Mux.Comma_CRT_Physical_Entry_Mux
begin

text \<open>
The sector-five boundary heads use the complete local source receipts of
their sector-six receivers. The guarded compiler determines and checks
the actual receiver of each source chart.
\<close>

ML \<open>
structure Comma_CRT_Physical_Head_Receipt_Batch =
struct
  fun check_with link sector charts scope =
    let
      val {selected,...} = Comma_CRT_Physical_Source_Closure.prepare_current link scope
      val {proofs,publish,...} = selected 250 sector charts
    in (proofs,publish scope) end

  fun check sector = check_with (K NONE) sector
end
\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Source_Charts
    val check = Comma_CRT_Physical_Head_Receipt_Batch.check
    val (receiving,updated) = check 6 [Entry (6,0,21),Entry (6,0,95)] lthy
    val (sources,scope) = check 5 [Entry (5,0,0),Near (5,0,1)] updated
    val context = Local_Theory.target_of scope
    val heads = Comma_CRT_Physical_Head_Readout.issue context
      [(Comma_CRT_Source_Partition.Zero,5),(Comma_CRT_Source_Partition.North,6)]
    val _ = (case Exn.capture (Comma_CRT_Physical_Head_Readout.issue context)
        [(Comma_CRT_Source_Partition.North,5)] of
      Exn.Exn (ERROR "Physical head lacks its checked source chart") => ()
    | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "Middle head proof accepted an earlier unchecked source")
  in #2 (Local_Theory.note ((Binding.name "comma_crt_physical_middle_head_readouts", []),
    receiving @ sources @ heads) scope) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_physical_middle_head_readouts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical sector-five head readout and receiving charts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Middle head proof depends on an oracle or skipped proof";
\<close>

end
