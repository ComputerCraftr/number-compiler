(* The graph and scope are fixed together. A request can select a
   subset of representatives, while every receiving label keeps the
   declared summary and guard of its original representative. *)
structure Comma_CRT_Guard_Batch =
struct
  type root = {offset: int, control: int, summary: int, guards: int list list}
  type receipt = {offset: int, guards: int list list, representative: thm,
    source: thm list, recurrence: thm list}

  fun prepare ctxt control_graph summary_graph roots =
    let
      fun declare (root as {offset,guards,...}: root) known =
        let
          val _ = if 0 <= offset andalso offset <= 90 andalso not (null guards)
            then List.app (fn guard => ignore (Comma_CRT_Guarded_Cofactor.guard guard)) guards
            else error "Invalid CRT guard batch declaration"
          val _ = if Inttab.defined known offset then error "Duplicate CRT graph representative" else ()
        in Inttab.update_new (offset,root) known end
      val graph = fold declare roots Inttab.empty
      val receivers = map (fn ({offset,summary,...}: root) => (offset,summary)) roots
      val regions = map (fn ({offset,guards,...}: root) => (offset,guards)) roots
      val checkers = Lazy.lazy (fn () =>
        let
          val recurrence = Comma_CRT_Synchronized_Replay.make_batched_guards regions ctxt
            control_graph summary_graph
          val entries = Comma_CRT_Entry_Guard.prepare ctxt
          val source = Comma_CRT_Source_Partition.make ctxt entries control_graph
        in (source,recurrence) end)
      fun issue source_limit recurrence_limit offsets =
        let
          val _ = if source_limit > 0 andalso recurrence_limit > 0 andalso not (null offsets)
            then () else error "CRT guard batch requires requests and positive budgets"
          val _ = if length offsets <= source_limit andalso length offsets <= recurrence_limit
            then () else error "CRT guard batch exceeds its request budget"
          val _ = if length (distinct (op =) offsets) = length offsets
            then () else error "CRT guard batch repeats a representative"
          val requested = map (fn offset => case Inttab.lookup graph offset of SOME root => root
            | NONE => error "CRT guard batch requests an undeclared representative") offsets
          val (source,recurrence) = Lazy.force checkers
          val source_left = Unsynchronized.ref source_limit
          val recurrence_left = Unsynchronized.ref recurrence_limit
          fun reserve remaining spent =
            if spent <= !remaining then remaining := !remaining - spent
            else error "CRT guard batch exceeds its invocation budget"
          fun check ({offset,control,summary,guards}: root) =
            let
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
                recurrence (!recurrence_left) guards control summary receivers
              val _ = reserve recurrence_left (issued + receiving + closure)
              val _ = if length sources = length proofs then ()
                else error "CRT guard batch lost a source or recurrence guard"
            in {offset=offset,guards=guards,representative=representative,source=sources,
              recurrence=proofs}: receipt end
          val receipts = map check requested
        in {receipts=receipts,source_used=source_limit - !source_left,
          recurrence_used=recurrence_limit - !recurrence_left} end
    in issue end

  fun issue ctxt control_graph summary_graph source_limit recurrence_limit roots offsets =
    prepare ctxt control_graph summary_graph roots source_limit recurrence_limit offsets
end
