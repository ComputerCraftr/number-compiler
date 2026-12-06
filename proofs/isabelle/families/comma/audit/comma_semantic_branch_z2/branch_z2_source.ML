(* Read precisely the original-source charts needed for the Z2 source. *)
fun comma_issue_z2_source lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first,control,...} = Comma_Branch_Source_Requests.make ctxt
    val next = Comma_Branch_Source_Requests.next
    val (first,initial_count) = first 29 (Comma_CRT_Source_Charts.Entry (2,0,0))
      [2,4,2,128] (@{term Comma_Round_Cross} $
        (@{term Comma_Entry} $ nat 1 $ nat 1 $ nat 80))
    val requests =
      [(30,80,[4,1,4,256],next 31 59), (31,59,[8,2,8,512],next 32 24),
       (32,24,[1,4,16,1024],next 33 29), (33,29,[2,1,32,1],next 34 7),
       (34,7,[4,2,64,2],next 35 3)]
    val controls = map control requests
    val summary = fold_rev (fn (cross,_) => fn rest =>
      @{thm comma_decade_exact_summary.crossing} OF [cross,rest]) controls
        @{thm comma_z2_tail_exact_summary}
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued Z2 crossing and complete ordered summary" (first :: summary :: map fst controls)
    val _ = writeln ("Z2 head source chart actions: " ^
      Int.toString (initial_count+fold (fn (_,n) => fn a => n+a) controls 0))
  in #2 (Local_Theory.note ((Binding.name "comma_z2_source_actions", []), [first,summary]) lthy) end
