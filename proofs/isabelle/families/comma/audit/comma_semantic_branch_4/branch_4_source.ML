(* Six source reads, confined to the two authenticated 4-branch charts. *)
fun comma_issue_4_branches lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first=first_at,control,...} = Comma_Branch_Source_Requests.make ctxt
    fun first start expected = first_at 24 start [1,1,8,4] expected
    val next = Comma_Branch_Source_Requests.next
    val crossed = Comma_Branch_Source_Requests.crossed
    val (nf,n1) = first (Comma_CRT_Source_Charts.Near (3,0,1)) (crossed 50)
    val (zf,n2) = first (Comma_CRT_Source_Charts.Entry (4,0,0)) (crossed 30)
    val (nc1,n3) = control (25,50,[2,2,16,8],next 26 40)
    val (nc2,n4) = control (26,40,[4,4,32,16],next 27 24)
    val (ns,n5) = control (27,24,[8,1,64,32],@{term Comma_Decade_Landmine} $ nat 0)
    val (zs,n6) = control (25,30,[2,2,16,8],@{term Comma_Decade_Fork} $ nat 3 $ nat 0)
    val nsummary = @{thm comma_decade_exact_summary.crossing} OF
      [nc1,@{thm comma_decade_exact_summary.crossing} OF
        [nc2,@{thm comma_decade_exact_summary.landmine} OF [ns]]]
    val zsummary = @{thm comma_decade_exact_summary.fork} OF [zs]
    val checked = [nf,nsummary,zf,zsummary]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued 4-branch crossings and ordered summaries" checked
    val _ = writeln ("4-branch source chart action counts: " ^
      commas (map Int.toString [n1,n2,n3,n4,n5,n6]))
  in #2 (Local_Theory.note ((Binding.name "comma_4_branch_source_actions", []),checked) lthy) end
