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
         decision 0 [(10,0),(5,1)]]
      val summary_rows =
        [Items [String "summary",Number 1,Number 4],
         Items [String "summary",Number 0,Number 4],
         Items [String "summary",Number 0,Number 5],
         Items [String "summary",Number 2,Number 4],
         decision 0 [(10,0),(5,3)]]
      val (control,lthy1) = Comma_CRT_Published_Proposals.materialize_definitions lthy 3 control_rows
      val (summary,lthy2) = Comma_CRT_Published_Proposals.materialize_definitions lthy1 5 summary_rows
      val ctxt = Local_Theory.target_of lthy2
      val prepared = Comma_CRT_Entry_Guard.prepare ctxt
      val guard = [10,4,127,1]
      val {proof=source,...} =
        Comma_CRT_Source_Read.authenticate_control ctxt prepared control guard 2 0 68
      val receiving_boxes = [[5,1,63,2],[5,1,64,2]]
      fun issue regions limit roots =
        Replay.make_closed_guards regions ctxt control summary limit [guard] 2 4 roots
      val {proofs,closure,...} = issue [(90,receiving_boxes)] 20 [(90,1)]
      val joint = (case proofs of [checked] => checked
        | _ => error "Published CRT reader lost its checked guard")
      val _ = if closure = 3 then () else error "CRT receiving union did not charge exact splits"
      val _ = (case Exn.capture (fn () =>
          Comma_CRT_Source_Read.authenticate_control ctxt prepared control guard 2 1 68) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "Published CRT reader accepted a mismatched physical source label")
      val _ = (case Exn.capture (fn () =>
          issue [(90,receiving_boxes)] 20 [(90,2)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "Published CRT reader accepted a changed receiving terminal")
      val _ = (case Exn.capture (fn () =>
          Replay.make_guarded ctxt control summary 20 [0,4,127,1] 2 4 [(90,1)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "Published CRT reader accepted an empty guard")
      fun refuse_cover work =
        (case Exn.capture work () of Exn.Exn (ERROR _) => ()
          | _ => error "CRT guard union accepted an uncovered or unbudgeted region")
      val _ = refuse_cover (fn () => issue [(90,[[5,1,63,2]])] 20 [(90,1)])
      val _ = refuse_cover (fn () => issue [(68,receiving_boxes)] 20 [(90,1)])
      val _ = refuse_cover (fn () => issue [(90,receiving_boxes)] 1 [(90,1)])
      val _ = refuse_cover (fn () =>
        Comma_CRT_Guard_Union.cover ctxt 3 [1,2,1,2047] [[1,1,1,2047],[1,2,2,2047]])
    in ([source,joint],lthy2) end
end
