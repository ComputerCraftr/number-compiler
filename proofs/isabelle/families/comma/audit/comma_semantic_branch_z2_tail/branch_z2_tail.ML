(* Read precisely the original-source charts needed for the Z2 tail summary. *)
fun comma_issue_z2_tail lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {control,...} = Comma_Branch_Source_Requests.make ctxt
    val next = Comma_Branch_Source_Requests.next
    val requests =
      [(35,3,[8,4,1,4],next 36 28), (36,28,[1,1,2,8],next 37 79),
       (37,79,[2,2,4,16],next 38 17), (38,17,[4,4,8,32],next 39 4)]
    val controls = map control requests
    val (last,count) = control (39,4,[8,1,16,64],@{term Comma_Decade_Landmine} $ nat 0)
    val summary = fold_rev (fn (cross,_) => fn rest =>
      @{thm comma_decade_exact_summary.crossing} OF [cross,rest]) controls
        (@{thm comma_decade_exact_summary.landmine} OF [last])
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued Z2 tail exact ordered summary" (summary :: last :: map fst controls)
    val _ = writeln ("Z2 tail source chart actions: " ^
      Int.toString (count+fold (fn (_,n) => fn a => n+a) controls 0))
  in #2 (Local_Theory.note ((Binding.name "comma_z2_source_tail_summary", []), [summary]) lthy) end
