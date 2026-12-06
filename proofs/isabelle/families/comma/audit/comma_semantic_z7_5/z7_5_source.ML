(* Authenticate the one original chart before issuing its ordered terminal. *)
fun comma_issue_z7_5_source lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first,...} = Comma_Branch_Source_Requests.make ctxt
    val (terminal,count) = first 5
      (Comma_CRT_Source_Charts.Entry (7,0,0)) [2,4,32,32]
      (@{term Comma_Round_Landmine} $ nat 0)
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued Z7 terminal" [terminal]
    val _ = writeln ("Z7 source issued " ^ Int.toString count ^ " chart actions")
  in #2 (Local_Theory.note
    ((Binding.name "comma_z7_5_chart_terminal", []), [terminal]) lthy) end
