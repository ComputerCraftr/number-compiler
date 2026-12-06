(* Four source reads share one prepared exact Entry guard. *)
fun comma_issue_branch_residuals lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first,...} = Comma_Branch_Source_Requests.make ctxt
    fun exact (start,expected) = first 19 start [8,2,32,256] expected
    val requests =
      [(Comma_CRT_Source_Charts.Near (2,0,1),
          @{term Comma_Round_Fork} $ nat 5 $ nat 0),
       (Comma_CRT_Source_Charts.Entry (3,0,0), @{term Comma_Round_Landmine} $ nat 0),
       (Comma_CRT_Source_Charts.Near (4,0,1), @{term Comma_Round_Landmine} $ nat 0),
       (Comma_CRT_Source_Charts.Entry (5,0,0),
          @{term Comma_Round_Cross} $ (@{term Comma_Entry} $ nat 1 $ nat 1 $ nat 15))]
    val actions = map exact requests
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued residual branch controls" (map fst actions)
    val _ = writeln ("Residual source chart action counts: " ^
      commas (map (Int.toString o snd) actions))
  in #2 (Local_Theory.note
    ((Binding.name "comma_branch_residual_source_actions", []), map fst actions) lthy) end
