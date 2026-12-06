(* Read precisely the original-source charts needed for the Z5 summary. *)
fun comma_issue_z5_summary lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {control,...} = Comma_Branch_Source_Requests.make ctxt
    val next = Comma_Branch_Source_Requests.next
    val (first,n1) = control (20,15,[1,4,64,512],next 21 58)
    val (second,n2) = control (21,58,[2,1,1,1024],next 22 46)
    val (last,n3) = control (22,46,[4,2,2,1],@{term Comma_Decade_Fork} $ nat 8 $ nat 0)
    val summary = @{thm comma_decade_exact_summary.crossing} OF
      [first,@{thm comma_decade_exact_summary.crossing} OF
        [second,@{thm comma_decade_exact_summary.fork} OF [last]]]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued Z5 exact ordered summary" [first,second,last,summary]
    val _ = writeln ("Z5 source chart action counts: " ^ commas (map Int.toString [n1,n2,n3]))
  in #2 (Local_Theory.note ((Binding.name "comma_z5_source_summary", []), [summary]) lthy) end
