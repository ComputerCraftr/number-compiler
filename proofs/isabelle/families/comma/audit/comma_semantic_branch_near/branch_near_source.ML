(* Source chart requests are checked by the existing guarded reader. *)
fun comma_issue_near_child lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first=first_at,control,...} = Comma_Branch_Source_Requests.make ctxt
    val next = Comma_Branch_Source_Requests.next
    val (first,initial_count) = first_at 12
      (Comma_CRT_Source_Charts.Near (3,0,1)) [1,1,32,2]
      (@{term Comma_Round_Cross} $ (@{term Comma_Entry} $ nat 1 $ nat 1 $ nat 50))
    val requests =
      [(13,50,[2,2,64,4],next 14 6), (14,6,[4,4,1,8],next 15 58),
       (15,58,[8,1,2,16],next 16 57), (16,57,[1,2,4,32],next 17 16),
       (17,16,[2,4,8,64],next 18 18), (18,18,[4,1,16,128],next 19 27)]
    val controls = map control requests
    val (stop,stop_count) = control
      (19,27,[8,2,32,256],@{term Comma_Decade_Fork} $ nat 3 $ nat 0)
    val terminal = @{thm comma_decade_exact_summary.fork} OF [stop]
    val summary = fold_rev (fn (cross,_) => fn rest =>
      @{thm comma_decade_exact_summary.crossing} OF [cross,rest]) controls terminal
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued near child crossing and exact ordered summary"
      (first :: summary :: stop :: map fst controls)
    val _ = writeln ("Near child issued " ^
      Int.toString (initial_count+stop_count+fold (fn (_,n) => fn a => n+a) controls 0) ^
      " source chart actions")
  in #2 (Local_Theory.note
    ((Binding.name "comma_near_child_source_actions", []), [first,summary]) lthy) end
