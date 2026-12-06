(* Confined source reads for the N3 branch and its two N5/Z5 children. *)
fun comma_issue_n3_branch lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first=first_at,control,...} = Comma_Branch_Source_Requests.make ctxt
    fun first start expected = first_at 25 start [2,2,16,8] expected
    val next = Comma_Branch_Source_Requests.next
    val (n3,n1) = first (Comma_CRT_Source_Charts.Near (2,0,1))
      (@{term Comma_Round_Fork} $ nat 5 $ nat 0)
    val (n5,n2) = first (Comma_CRT_Source_Charts.Near (4,0,1))
      (@{term Comma_Round_Landmine} $ nat 0)
    val (z5,n3c) = first (Comma_CRT_Source_Charts.Entry (5,0,0))
      (@{term Comma_Round_Cross} $ (@{term Comma_Entry} $ nat 1 $ nat 1 $ nat 15))
    val (c1,n4) = control (26,15,[4,4,32,16],next 27 18)
    val (c2,n5c) = control (27,18,[8,1,64,32],next 28 79)
    val (stop,n6) = control (28,79,[1,2,1,64],@{term Comma_Decade_Landmine} $ nat 0)
    val summary = @{thm comma_decade_exact_summary.crossing} OF
      [c1,@{thm comma_decade_exact_summary.crossing} OF
        [c2,@{thm comma_decade_exact_summary.landmine} OF [stop]]]
    val checked = [n3,n5,z5,summary]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued N3 branch and exact Z5 summary" checked
    val _ = writeln ("N3 source chart action counts: " ^
      commas (map Int.toString [n1,n2,n3c,n4,n5c,n6]))
  in #2 (Local_Theory.note ((Binding.name "comma_n3_branch_source_actions", []),checked) lthy) end
