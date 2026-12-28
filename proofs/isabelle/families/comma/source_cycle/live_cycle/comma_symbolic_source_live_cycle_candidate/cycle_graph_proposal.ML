(* Data-only finite graph search. No graph result is a theorem: the existing
   source point issuer independently certifies each proposed physical edge. *)
structure Comma_Source_Cycle_Graph =
struct
  type point = int * int * int
  datatype result = Dead | Fork of int * int * int * int
  structure Points = Table
  (
    type key = point
    fun ord ((a,b,c),(x,y,z)) =
      (case int_ord (a,x) of EQUAL =>
        (case int_ord (b,y) of EQUAL => int_ord (c,z) | r => r)
      | r => r)
  )

  fun number label value =
    if value >= 0 then value else error (label ^ " is negative")

  val initial_source = @{code comma_cycle_proposal_initial}
  val source_move = @{code comma_cycle_proposal_move}

  fun issue lthy =
    let
      val point_ids = Unsynchronized.ref Points.empty
      val points = Unsynchronized.ref Inttab.empty
      val edges = Unsynchronized.ref Inttab.empty
      val pending = Unsynchronized.ref ([]: int list)
      val size = Unsynchronized.ref 0
      val moves = Unsynchronized.ref 0
      fun enqueue point =
        (case Points.lookup (!point_ids) point of
          SOME id => id
        | NONE =>
            let
              val id = !size
              val _ = if id < 14784 then () else error "Source graph exceeded its checked work bound"
              val _ = size := id+1
              val _ = point_ids := Points.update_new (point,id) (!point_ids)
              val _ = points := Inttab.update_new (id,point) (!points)
              val _ = pending := id :: !pending
            in id end)
      fun get_point id = (case Inttab.lookup (!points) id of SOME q => q
        | NONE => error "Missing source graph boundary")
      fun get_edge id = (case Inttab.lookup (!edges) id of SOME e => e
        | NONE => error "Missing source graph output")
      fun follow start_phase position =
        let
          fun loop phase crossings state count =
            if count >= 14784 then error "Source point exceeded finite work bound"
            else
              let
                val _ = moves := !moves + 1
                val result = (case state of [tag,f,delta,x] =>
                    source_move phase tag f delta x
                  | _ => error "Source position has an invalid shape")
              in
                case result of
                  [0,tag,f,delta,x] =>
                    if delta = 0 then loop phase crossings [tag,f,delta,x] (count+1)
                    else error "Source step changed its local scale without crossing"
                | [1,0,1,1,x] =>
                    if x <= 90 then loop ((phase+1) mod 924) (crossings+1) [0,1,0,x] (count+1)
                    else error "Source crossing offset is out of range"
                | [2,digit,0] =>
                    if 2 <= digit andalso digit <= 9 then SOME (crossings,digit,phase)
                    else error "Source fork digit is out of range"
                | [3,0] => NONE
                | _ => error "Source step returned an unsupported physical control"
              end
        in loop start_phase 0 position 0 end
      fun process id =
        let
          val (kind,digit,phase) = get_point id
          val _ = if (kind = 0 orelse kind = 1) andalso 2 <= digit andalso digit <= 9
              andalso 0 <= phase andalso phase < 924 then ()
            else error "Invalid physical source graph boundary"
          val initial = initial_source kind digit phase
          val result = (case follow phase initial of NONE => Dead
            | SOME (crossings,child_digit,child_phase) =>
                let
                  val north = enqueue (0,child_digit,child_phase)
                  val zero = enqueue (1,child_digit,child_phase)
                in Fork (crossings,child_digit,north,zero) end)
        in edges := Inttab.update_new (id,result) (!edges) end
      fun drain () =
        (case !pending of [] => ()
        | id::rest => (pending := rest; process id; drain ()))
      val initial = enqueue (0,2,10)
      val _ = drain ()
      val _ = if !size = 14784 then () else error "Source graph extent changed"
      val _ = writeln ("Comma proposal source graph: " ^ Int.toString (!size) ^
        " states, " ^ Int.toString (!moves) ^ " source moves")
      fun add_parent child parent tab = Inttab.map_default (child,[]) (cons parent) tab
      fun record (id,result) (reverse,counts,dead) =
        (case result of
          Dead => (reverse,Inttab.update_new (id,0) counts,id::dead)
        | Fork (_,_,north,zero) =>
            (reverse |> add_parent north id |> add_parent zero id,
             Inttab.update_new (id,2) counts,dead))
      val (reverse,initial_counts,initial_dead) = Inttab.fold record (!edges)
        (Inttab.empty,Inttab.empty,[])
      val counts = Unsynchronized.ref initial_counts
      val live = Unsynchronized.ref (Intset.make (0 upto (!size-1)))
      val deletions = Unsynchronized.ref initial_dead
      fun parents id = the_default [] (Inttab.lookup reverse id)
      fun remove_parent id =
        if not (Intset.member (!live) id) then ()
        else
          let
            val n = (case Inttab.lookup (!counts) id of SOME value => value
              | NONE => error "Missing source successor count")
            val _ = if n > 0 then () else error "Invalid source successor count"
            val updated = n-1
            val _ = counts := Inttab.update (id,updated) (!counts)
            val _ = if updated = 0 then deletions := id :: !deletions else ()
          in () end
      fun prune () =
        (case !deletions of [] => ()
        | id::rest =>
            (deletions := rest;
             if Intset.member (!live) id then
               (live := Intset.remove id (!live); List.app remove_parent (parents id))
             else ();
             prune ()))
      val _ = prune ()
      val _ = if length (Intset.dest (!live)) = 314 andalso Intset.member (!live) initial
        then () else error "Live source graph does not have the expected cycle extent"
      fun nat n = HOLogic.mk_number @{typ nat} (number "source output" n)
      fun row id =
        let
          val (kind,digit,phase) = get_point id
          val (crossings,fork_digit,north,zero) = (case get_edge id of
              Fork values => values | Dead => error "A live source is a landmine")
          val surviving = filter (Intset.member (!live)) [north,zero]
          val next = (case surviving of [value] => value
            | _ => error "A live source has non-unique live children")
          val q = HOLogic.mk_prod (if kind = 0 then @{term Comma_N} else @{term Comma_Z},
            HOLogic.mk_prod (nat digit,nat phase))
        in (HOLogic.mk_prod (q,HOLogic.mk_prod (nat crossings,nat fork_digit)),next,crossings) end
      fun orbit index id seen total rows =
        if index = 314 then
          if id = initial andalso total = 924 andalso Intset.size seen = 314
          then rev rows else error "Live source orbit did not return with its original clock"
        else if Intset.member seen id then error "Live source orbit returned early"
        else
          let val (entry,next,crossings) = row id
          in orbit (index+1) next (Intset.insert id seen) (total+crossings) (entry::rows) end
      val rows = orbit 0 initial Intset.empty 0 []
      val proposal = HOLogic.mk_list @{typ "comma_boundary_state \<times> nat \<times> nat"} rows
      val ((_,(_,definition)),defined) = Local_Theory.define
        ((Binding.name "comma_source_live_cycle_candidate",NoSyn),
          ((Binding.empty,[]),proposal)) lthy
      (* Issuer and writer read the object equality, including the ordered list. *)
      val equation = definition RS @{thm meta_eq_to_obj_eq}
      val (_,next) = Local_Theory.note
        ((Binding.name "comma_source_live_cycle_candidate_def",[]),[equation]) defined
    in next end
end
