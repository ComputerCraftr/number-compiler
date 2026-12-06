(* The proposal only schedules dependencies. The guarded source checker
   still proves every actual transition, reader and receiving receipt. *)
structure Comma_CRT_Physical_Head_Scope =
struct
  open Comma_CRT_Proposals
  open Comma_CRT_Source_Charts
  structure Boundary = Comma_CRT_Source_Partition
  structure Physical = Comma_CRT_Physical_Source_Closure

  val sector_three_heads = [(Boundary.Zero,3),(Boundary.North,4)]

  fun initial (Boundary.North,digit) = Near (digit-1,0,1)
    | initial (Boundary.Zero,digit) = Entry (digit,0,0)

  fun coordinate (Entry (sector,shift,_)) = (sector,shift)
    | coordinate (Near (sector,shift,_)) = (sector,shift)

  fun plan thy requests =
    let
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
      fun object (Object fields) = fields | object _ = error "Malformed head scope proposal"
      val source = object (field "source_control" (object proposal))
      val bindings = (case field "bindings" source of Items rows => rows
        | _ => error "Missing head scope source bindings")

      fun receiving (Items [Number _,target]) = chart target
        | receiving _ = error "Malformed guarded Entry dependency"
      fun binding (Items [String "entry",position,Number _,Number displacement,Number _,Items arms]) =
            (chart_term (chart position),(SOME displacement,map receiving arms))
        | binding (Items [String "near",position,Number _,Number _,Items [String "next",target]]) =
            (chart_term (chart position),(NONE,[chart target]))
        | binding (Items [String "near",position,Number _,Number _,Items [String "stop",Number _]]) =
            (chart_term (chart position),(NONE,[]))
        | binding (Items [String "cross",position,Number _,Number _]) =
            (chart_term (chart position),(NONE,[]))
        | binding _ = error "Malformed head scope dependency"
      val dependencies = fold (Termtab.update_new o binding) bindings Termtab.empty
      val checked = Physical.Sector_Receipts.get thy

      fun visit previous position (state as (seen,frontier,mux)) =
        let
          val key = chart_term position
          val (sector,shift) = coordinate position
        in
          if shift = 1 then
            (case position of Entry (1,1,_) => state | _ => error "Foreign source decade seam")
          else if shift <> 0 orelse sector < previous then
            error "Head scope proposal has a reversed sector dependency"
          else if Termtab.defined checked key then state
          else
            let
              fun add charts = if exists (fn c => c = position) charts then charts else position :: charts
              val starts = if sector > previous then Inttab.map_default (sector,[]) add frontier else frontier
            in
              if Termtab.defined seen key then (seen,starts,mux)
              else
                let
                  val (displacement,children) = (case Termtab.lookup dependencies key of
                    SOME record => record | NONE => error "Head scope proposal omitted a receiving chart")
                  val ordered = if displacement = SOME 230 then position :: mux else mux
                in fold (visit sector) children (Termtab.update_new (key,()) seen,starts,ordered) end
            end
        end
      val (_,frontier,mux) =
        fold (visit 0 o initial) requests (Termtab.empty,Inttab.empty,[])
    in {frontiers=rev (Inttab.dest frontier),mux=rev mux} end

  fun source_receipts requests lthy =
    let
      val thy = Proof_Context.theory_of (Local_Theory.target_of lthy)
      val {frontiers,...} = plan thy requests
      val link = Comma_CRT_Entry_Mux.receiving thy
      fun publish (sector,charts) (proofs,scope) =
        let
          val _ = Comma_Proof_Profile.report ("CRT head frontier sector=" ^
            Int.toString sector ^ " requested_charts=" ^ Int.toString (length charts))
          val (checked,updated) = Comma_CRT_Physical_Head_Receipt_Batch.check_with link sector charts scope
        in (checked @ proofs,updated) end
    in fold publish frontiers ([],lthy) end
end
