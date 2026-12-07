(* Exercise three checked physical-source class roots over the full single
   indexed graph, closing only their finite dead-descendant component. *)
structure Comma_Future_Indexed_Graph_Smoke =
struct
  open Comma_CRT_Proposals
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val api = Comma_CRT_Indexed_Future_Payloads.require (Proof_Context.theory_of ctxt)
      val scope = Comma_Future_Indexed_Graph.make ctxt api 32 32
      val _ = map (#issue scope) [7,8,39]
      val keys = #keys scope ()
      val _ = if length keys = 9 then () else error "Unexpected dead component extent"
      val complete = #issue_group scope keys
      val _ = if #keys scope () = keys then () else error "Dead component omitted a successor"
      val _ = if List.all (fn key => List.all (fn child => member (op =) keys child)
          (#targets scope key)) keys then () else error "Dead component is not closed"
      val _ = if #issued scope () = 9 andalso #dead_issued scope () = 9 then ()
        else error "Indexed Future graph did not share dead receipts"
      val closed = #close_group scope keys
      val accepted_reads = #reads scope ()
      val accepted_issued = #issued scope ()
      val accepted_dead = #dead_issued scope ()
      fun rejects label action = (case Exn.capture action () of Exn.Exn (ERROR _) => ()
        | Exn.Exn exn => Exn.reraise exn | _ => error ("Indexed graph accepted " ^ label))
      val _ = rejects "a foreign class" (fn () => #issue scope (#count api))
      val _ = rejects "an empty class group" (fn () => #issue_group scope [])
      val _ = rejects "a duplicate class group" (fn () => #issue_group scope [7,7])
      val _ = rejects "a group missing its ordered successors" (fn () => #close_group scope [7])
      val seven = #row scope 7
      val changed = HOLogic.mk_prod (Graph.nat_option (SOME 2427),Graph.nat_option (SOME 0))
      val bad = HOLogic.mk_Trueprop (HOLogic.mk_eq (#children scope $ nat 7,changed))
      val _ = rejects "swapped ordered slots" (fn () => Goal.prove ctxt [] [] bad
        (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps [#children seven])) 1))
      val _ = writeln ("Indexed Future dead component roots=7,8,39 classes=" ^ Int.toString (length keys) ^
        " issued=" ^ Int.toString accepted_issued ^ " dead=" ^ Int.toString accepted_dead ^
        " row_lookups=" ^ Int.toString accepted_reads ^
        " refused_row_lookups=" ^ Int.toString (#reads scope () - accepted_reads))
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "indexed Future dead component" [closed,complete]
    in #2 (Local_Theory.note ((Binding.name "comma_future_indexed_dead_component",[]),
      [closed,complete]) lthy) end
end
