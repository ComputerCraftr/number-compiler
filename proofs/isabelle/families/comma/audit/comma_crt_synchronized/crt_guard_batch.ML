(* Invocation-scoped receipt issuance: no proof escapes until every source,
   recurrence and receiving-region obligation has succeeded. *)
structure Comma_CRT_Guard_Batch =
struct
  type request = {offset: int, control: int, summary: int, guards: int list list,
    receivers: (int * int) list, regions: (int * int list list) list}
  type receipt = {offset: int, guards: int list list, representative: thm,
    source: thm list, recurrence: thm list}

  fun issue ctxt control_graph summary_graph source_limit recurrence_limit requests =
    let
      val _ = if source_limit > 0 andalso recurrence_limit > 0 andalso not (null requests)
        then () else error "CRT guard batch requires requests and positive budgets"
      val _ = if length requests <= source_limit andalso length requests <= recurrence_limit
        then () else error "CRT guard batch exceeds its request budget"
      val offsets = map (fn ({offset,...}: request) => offset) requests
      val _ = if length (distinct (op =) offsets) = length offsets then ()
        else error "CRT guard batch repeats a representative"
      val prepared = Comma_CRT_Entry_Guard.prepare ctxt
      val source = Comma_CRT_Source_Partition.make ctxt prepared control_graph
      val source_left = Unsynchronized.ref source_limit
      val recurrence_left = Unsynchronized.ref recurrence_limit
      fun reserve remaining spent =
        if spent <= !remaining then remaining := !remaining - spent
        else error "CRT guard batch exceeds its invocation budget"
      fun request ({offset,control,summary,guards,receivers,regions}: request) =
        let
          val _ = if null guards then error "CRT guard batch request has no guards" else ()
          val representative = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop
            (HOLogic.mk_mem (Comma_CRT_Proposals.nat offset,
              @{term "set comma_offset_representatives"})))
            (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps
              @{thms comma_offset_representatives_def})) 1)
          fun check_source guard =
            let
              val {proof,issued,...} = source (!source_left) control guard offset
              val _ = reserve source_left issued
            in proof end
          val sources = map check_source guards
          val {proofs,issued,receiving,closure,...} =
            Comma_CRT_Synchronized_Replay.make_closed_guards regions ctxt
              control_graph summary_graph (!recurrence_left) guards control summary receivers
          val _ = reserve recurrence_left (issued + receiving + closure)
          val _ = if length sources = length proofs then ()
            else error "CRT guard batch lost a source or recurrence guard"
        in {offset=offset,guards=guards,representative=representative,source=sources,
          recurrence=proofs}: receipt end
      val receipts = map request requests
    in {receipts=receipts,source_used=source_limit - !source_left,
      recurrence_used=recurrence_limit - !recurrence_left} end
end
