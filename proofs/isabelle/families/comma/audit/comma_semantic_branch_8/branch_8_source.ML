(* Six source reads, confined to the two authenticated 8-branch charts. *)
fun comma_issue_8_branches lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first=first_at,control,...} = Comma_Branch_Source_Requests.make ctxt
    fun first start expected = first_at 22 start [4,2,2,1] expected
    val next = Comma_Branch_Source_Requests.next
    val crossed = Comma_Branch_Source_Requests.crossed
    val (nf,n1) = first (Comma_CRT_Source_Charts.Near (7,0,1)) (crossed 13)
    val (zf,n2) = first (Comma_CRT_Source_Charts.Entry (8,0,0)) (crossed 20)
    val (nc,n3) = control (23,13,[8,4,4,2],next 24 3)
    val (ns,n4) = control (24,3,[1,1,8,4],@{term Comma_Decade_Fork} $ nat 4 $ nat 0)
    val (zc,n5) = control (23,20,[8,4,4,2],next 24 46)
    val (zs,n6) = control (24,46,[1,1,8,4],@{term Comma_Decade_Landmine} $ nat 0)
    val nsummary = @{thm comma_decade_exact_summary.crossing} OF
      [nc,@{thm comma_decade_exact_summary.fork} OF [ns]]
    val zsummary = @{thm comma_decade_exact_summary.crossing} OF
      [zc,@{thm comma_decade_exact_summary.landmine} OF [zs]]
    val checked = [nf,nsummary,zf,zsummary]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued 8-branch crossings and ordered summaries" checked
    val _ = writeln ("8-branch source chart action counts: " ^
      commas (map Int.toString [n1,n2,n3,n4,n5,n6]))
  in #2 (Local_Theory.note ((Binding.name "comma_8_branch_source_actions", []),checked) lthy) end
