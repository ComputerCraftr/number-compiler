(* Bounded physical crossings bind source and recurrence to one published
   graph, including arrivals whose source rows are checked in another batch. *)
structure Comma_CRT_Published_Reader_Smoke =
struct
  open Comma_CRT_Proposals
  structure Replay = Comma_CRT_Synchronized_Replay
  fun decision axis edges = Items [String "branch",Number axis,Items
    (map (fn (mask,node) => Items [Number mask,Number node]) edges)]

  fun publish lthy =
    let
      val control_rows =
        [Items [String "cross",Number 90],Items [String "cross",Number 68],
         decision 0 [(10,0),(5,1)],Items [String "stop",Number 4],
         Items [String "cross",Number 20],Items [String "cross",Number 58],
         Items [String "stop",Number 0]]
      val summary_rows =
        [Items [String "summary",Number 1,Number 4],
         Items [String "summary",Number 0,Number 4],
         Items [String "summary",Number 0,Number 5],
         Items [String "summary",Number 2,Number 4],
         decision 0 [(10,0),(5,3)],
         Items [String "summary",Number 2,Number 0],
         Items [String "summary",Number 1,Number 0],
         Items [String "summary",Number 0,Number 0]]
      val (control,lthy1) = Comma_CRT_Published_Proposals.materialize_definitions lthy 7 control_rows
      val (summary,lthy2) = Comma_CRT_Published_Proposals.materialize_definitions lthy1 8 summary_rows
    in ((control,summary),lthy2) end

  val guard = [10,4,127,1]
  val receiving_boxes = [[5,1,63,2],[5,1,64,2]]
  fun left control_id: Comma_CRT_Guard_Batch.root =
    {offset=68,control=control_id,summary=4,guards=[guard]}
  fun right control_id summary_id boxes: Comma_CRT_Guard_Batch.root =
    {offset=90,control=control_id,summary=summary_id,guards=boxes}
  val roots = [left 2,right 3 1 receiving_boxes]
  val offset_six: Comma_CRT_Guard_Batch.root =
    {offset=6,control=4,summary=5,guards=[[4,4,77,1]]}
  val offset_twenty: Comma_CRT_Guard_Batch.root =
    {offset=20,control=5,summary=6,guards=[[8,1,27,2]]}
  val offset_fifty_eight: Comma_CRT_Guard_Batch.root =
    {offset=58,control=6,summary=7,guards=[[1,2,54,4]]}
  val longer_region = [offset_six,offset_twenty,offset_fifty_eight]

  fun check lthy =
    let
      val ((control,summary),lthy2) = publish lthy
      val ctxt = Local_Theory.target_of lthy2
      fun batch src_budget rec_budget scope demand =
        Comma_CRT_Guard_Batch.issue ctxt control summary src_budget rec_budget scope demand
      val issued = batch 250 40 roots [68,90]
      val request = Comma_CRT_Guard_Batch.prepare ctxt control summary (roots @ longer_region)
      val cross_only = request 250 40 [68]
      val stop_only = request 250 40 [90]
      val _ = if map #offset (#receipts cross_only @ #receipts stop_only) = [68,90]
          andalso #source_used cross_only > 0 andalso #recurrence_used stop_only > 0 then ()
        else error "A prepared CRT graph did not retain its exact receiving scope"
      val first = request 250 40 [6]
      val next = request 250 40 [20,58]
      val joined = #receipts first @ #receipts next
      val _ = if map #offset joined = [6,20,58] then ()
        else error "CRT graph lost the source rows of a two-crossing request"
      fun facts ({source,recurrence,...}: Comma_CRT_Guard_Batch.receipt) = source @ recurrence
      val verified = (case #receipts issued of
          [{source=[_],recurrence=[_],...},
           {source=[_,_],recurrence=[_,_],...}] =>
             maps facts (#receipts issued @ joined)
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
      val _ = refuse (fn () => batch 250 40 [offset_six,offset_fifty_eight] [6])
      val _ = refuse (fn () => batch 250 40 [left 2,right 2 1 receiving_boxes] [68,90])
      val _ = refuse (fn () => Replay.make_guarded ctxt control summary 20 [0,4,127,1] 2 4 [(90,1)])
      val _ = refuse (fn () =>
        Comma_CRT_Guard_Union.cover ctxt 3 [1,2,1,2047] [[1,1,1,2047],[1,2,2,2047]])
      val declared = roots @ longer_region
      val regions = map (fn ({offset,guards,...}: Comma_CRT_Guard_Batch.root) =>
        (offset,guards)) declared
      val receivers = map (fn ({offset,summary,...}: Comma_CRT_Guard_Batch.root) =>
        (offset,summary)) declared
      val (raw_scope,_) = Replay.prepare_regions regions
      val ((named,(_,definition)),lthy3) = Local_Theory.define
        ((Binding.name "crt_bounded_scope",NoSyn),
          ((Binding.name "crt_bounded_scope_def",[]),raw_scope)) lthy2
      val scoped = Replay.prepare_named_scope lthy3 named definition regions
      val _ = Replay.reject_wrong_named_scope lthy3 named definition regions
      val {proofs=[named_cross],...} = Replay.make_closed_guards_named scoped lthy3
        control summary 40 [guard] 2 4 receivers
      val expected = hd (#recurrence (hd (#receipts cross_only)))
      val scope_context = Local_Theory.target_of lthy3
      val scope_def = Morphism.thm (Local_Theory.target_morphism lthy3) definition
      val actual = Local_Defs.unfold scope_context [scope_def] named_cross
      val _ = if Thm.prop_of actual aconv Thm.prop_of expected then ()
        else error "CRT named scope changed the checked recurrence"
    in (verified @ [named_cross],lthy3) end
end
