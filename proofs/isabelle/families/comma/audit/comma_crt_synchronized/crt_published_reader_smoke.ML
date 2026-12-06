(* A bounded physical 68-to-90 crossing binds source and recurrence to one
   published reader. It does not establish full-domain summary closure. *)
structure Comma_CRT_Published_Reader_Smoke =
struct
  open Comma_CRT_Proposals
  structure Replay = Comma_CRT_Synchronized_Replay
  fun decision axis edges = Items [String "branch",Number axis,Items
    (map (fn (mask,node) => Items [Number mask,Number node]) edges)]

  fun check lthy =
    let
      val control_rows =
        [Items [String "cross",Number 90],Items [String "cross",Number 68],
         decision 0 [(10,0),(5,1)],Items [String "stop",Number 4]]
      val summary_rows =
        [Items [String "summary",Number 1,Number 4],
         Items [String "summary",Number 0,Number 4],
         Items [String "summary",Number 0,Number 5],
         Items [String "summary",Number 2,Number 4],
         decision 0 [(10,0),(5,3)]]
      val (control,lthy1) = Comma_CRT_Published_Proposals.materialize_definitions lthy 4 control_rows
      val (summary,lthy2) = Comma_CRT_Published_Proposals.materialize_definitions lthy1 5 summary_rows
      val ctxt = Local_Theory.target_of lthy2
      val guard = [10,4,127,1]
      val receiving_boxes = [[5,1,63,2],[5,1,64,2]]
      fun left control_id: Comma_CRT_Guard_Batch.root =
        {offset=68,control=control_id,summary=4,guards=[guard]}
      fun right control_id summary_id boxes: Comma_CRT_Guard_Batch.root =
        {offset=90,control=control_id,summary=summary_id,guards=boxes}
      val roots = [left 2,right 3 1 receiving_boxes]
      fun batch src_budget rec_budget scope demand =
        Comma_CRT_Guard_Batch.issue ctxt control summary src_budget rec_budget scope demand
      val issued = batch 250 40 roots [68,90]
      val request = Comma_CRT_Guard_Batch.prepare ctxt control summary roots
      val cross_only = request 250 40 [68]
      val stop_only = request 250 40 [90]
      val _ = if map #offset (#receipts cross_only @ #receipts stop_only) = [68,90]
          andalso #source_used cross_only > 0 andalso #recurrence_used stop_only > 0 then ()
        else error "A prepared CRT graph did not retain its exact receiving scope"
      val verified = (case #receipts issued of
          [{source=[_],recurrence=[_],...},
           {source=[_,_],recurrence=[_,_],...}] =>
             maps (fn ({source,recurrence,...}: Comma_CRT_Guard_Batch.receipt) =>
               source @ recurrence) (#receipts issued)
        | _ => error "CRT batch lost a published guard")
      val _ = if #source_used issued > 0 andalso #recurrence_used issued > 0 then ()
        else error "CRT batch did not charge its checked work"
      fun refuse work =
        (case Exn.capture work () of Exn.Exn (ERROR _) => ()
          | _ => error "CRT batch accepted an incorrect, uncovered or unbudgeted request")
      val _ = refuse (fn () => request 1 40 [68])
      val _ = refuse (fn () => request 250 40 [68,71])
      val _ = refuse (fn () => batch 250 1 roots [68])
      val _ = refuse (fn () => batch 250 40 [left 1,right 3 1 receiving_boxes] [68])
      val _ = refuse (fn () => batch 250 40 [left 2,right 3 2 receiving_boxes] [68])
      val _ = refuse (fn () => batch 250 40 [left 2,right 3 1 [[5,1,63,2]]] [68])
      val _ = refuse (fn () => batch 250 40 [left 2] [68])
      val _ = refuse (fn () => batch 250 40 [left 2,right 2 1 receiving_boxes] [68,90])
      val _ = refuse (fn () => Replay.make_guarded ctxt control summary 20 [0,4,127,1] 2 4 [(90,1)])
      val _ = refuse (fn () =>
        Comma_CRT_Guard_Union.cover ctxt 3 [1,2,1,2047] [[1,1,1,2047],[1,2,2,2047]])
    in (verified,lthy2) end
end
