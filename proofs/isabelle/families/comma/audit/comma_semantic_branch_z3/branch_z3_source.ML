(* Source chart requests are checked by the existing guarded reader. *)
fun comma_issue_z3_branch lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    open Comma_CRT_Proposals
    val {first=first_at,control,...} = Comma_Branch_Source_Requests.make ctxt
    val next = Comma_Branch_Source_Requests.next
    val (first,initial_count) = first_at 25
      (Comma_CRT_Source_Charts.Entry (3,0,0)) [2,2,16,8]
      (@{term Comma_Round_Cross} $ (@{term Comma_Entry} $ nat 1 $ nat 1 $ nat 90))
    val (n2_first,n2_count) = first_at 29
      (Comma_CRT_Source_Charts.Near (1,0,1)) [2,4,2,128] (@{term Comma_Round_Landmine} $ nat 0)
    val requests =
      [(26,90,[4,4,32,16],next 27 17), (27,17,[8,1,64,32],next 28 28),
       (28,28,[1,2,1,64],next 29 59)]
    val controls = map control requests
    val (stop,stop_count) = control
      (29,59,[2,4,2,128],@{term Comma_Decade_Fork} $ nat 2 $ nat 0)
    val terminal = @{thm comma_decade_exact_summary.fork} OF [stop]
    val summary = fold_rev (fn (cross,_) => fn rest =>
      @{thm comma_decade_exact_summary.crossing} OF [cross,rest]) controls terminal
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
      "Source-issued Z3 fork and N2 landmine"
      (first :: n2_first :: summary :: stop :: map fst controls)
    val _ = writeln ("Z3 and N2 issued " ^
      Int.toString (initial_count+n2_count+stop_count+fold (fn (_,n) => fn a => n+a) controls 0) ^
      " source chart actions")
  in #2 (Local_Theory.note
    ((Binding.name "comma_z3_branch_source_actions", []), [first,summary,n2_first]) lthy) end
