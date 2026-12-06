theory Comma_CRT_Physical_Heads_4_5
  imports Comma_CRT_Physical_Heads_4_5_Receivers.Comma_CRT_Physical_Heads_4_5_Receivers
begin

text \<open>
The sector-four boundary heads consume the guarded sector-five source
receipts. Each receiving chart is checked against its exact successors.
\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Source_Charts
    val check = Comma_CRT_Physical_Head_Receipt_Batch.check
    val receiving = Comma_CRT_Entry_Mux.receiving
      (Proof_Context.theory_of (Local_Theory.target_of lthy))
    val (at_six,scope_six) = Comma_CRT_Physical_Head_Receipt_Batch.check_with receiving 6
      (map (fn offset => Entry (6,0,offset)) [9,15,20,29,35,40,55,75]) lthy
    val (at_five,scope_five) = check 5
      (map (fn offset => Entry (5,0,offset)) [13,33,94]) scope_six
    val (at_four,scope_four) = check 4 [Entry (4,0,0),Near (4,0,1)] scope_five
    val ctxt = Local_Theory.target_of scope_four
    val heads = Comma_CRT_Physical_Head_Readout.issue ctxt
      [(Comma_CRT_Source_Partition.Zero,4),(Comma_CRT_Source_Partition.North,5)]
  in #2 (Local_Theory.note ((Binding.name "comma_crt_sector_four_head_readouts", []),
    at_six @ at_five @ at_four @ heads) scope_four) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_sector_four_head_readouts};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "physical sector-four head readout and receiving charts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Sector-four head proof depends on an oracle or skipped proof";
\<close>

end
