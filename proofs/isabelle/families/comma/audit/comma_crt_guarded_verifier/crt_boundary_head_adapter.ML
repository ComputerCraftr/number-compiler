(* A structural proposal is inert. Only a source partition theorem binds a
   particular proposed control reader to its physical N or Z boundary. *)
structure Comma_CRT_Boundary_Head_Adapter =
struct
  open Comma_CRT_Proposals
  structure Source = Comma_CRT_Source_Partition
  type head = {side: Source.boundary_side, digit: int, control: int}

  fun matches Source.North digit (Items [String "near",Number a,Number 0,Number 1]) =
        a = digit-1
    | matches Source.Zero digit (Items [String "entry",Number a,Number 0,Number 0]) =
        a = digit
    | matches _ _ _ = false

  fun prepare ctxt entry_guard max_nodes proposal =
    let
      val top = (case proposal of Object fields => fields | _ => error "Boundary proposal is not an object")
      val _ = if eq_set (op =) (Symtab.keys top,
        ["schema","domains","source_control","nodes","readers","classes"])
        then () else error "Boundary proposal fields differ"
      val _ = (case field "schema" top of String "comma-crt-boundary-future-proposal-v1" => ()
        | _ => error "Boundary proposal schema differs")
      val _ = (case field "domains" top of Items [Number 4,Number 3,Number 7,Number 11] => ()
        | _ => error "Boundary proposal clock domains differ")
      val source = (case field "source_control" top of Object fields => fields
        | _ => error "Boundary proposal source is not an object")
      val _ = if eq_set (op =) (Symtab.keys source,["schema","domains","nodes","roots","bindings"])
        then () else error "Boundary source fields differ"
      val _ = (case field "schema" source of String "comma-crt-source-control-dag-v1" => ()
        | _ => error "Boundary control schema differs")
      val _ = (case field "domains" source of Items [Number 4,Number 3,Number 7,Number 11] => ()
        | _ => error "Boundary control clock domains differ")
      val nodes = (case field "nodes" source of Items rows => rows | _ => error "Malformed boundary nodes")
      val bindings = (case field "bindings" source of Items rows => rows | _ => error "Malformed boundary bindings")
      val readers = (case field "readers" top of Items rows => rows | _ => error "Malformed boundary readers")
      val (graph,local_ctxt) = materialize_in true ctxt max_nodes nodes
      val expected = maps (fn side => map (fn digit => (side,digit)) (2 upto 9))
        [Source.North,Source.Zero]
      fun side_name Source.North = "N" | side_name Source.Zero = "Z"
      fun binding (Items [String "entry",input,Number root,Number _,Number _,Items _]) = (input,root)
        | binding (Items [String "near",input,Number root,Number _,Items _]) = (input,root)
        | binding (Items [String "cross",input,Number root,Number _]) = (input,root)
        | binding _ = error "Malformed boundary source binding"
      val source_rows = map binding bindings
      fun head (side,digit) =
        let
          val candidates = map_filter (fn (input,root) =>
            if matches side digit input then SOME root else NONE) source_rows
          val control = (case candidates of [id] => id
            | _ => error "Boundary head needs exactly one source binding")
          val _ = if #kind (get graph control) = Control then ()
            else error "Boundary head source root is not a control reader"
        in {side=side,digit=digit,control=control}: head end
      val heads = map head expected
      fun reader ((side,digit),Items [String kind,Number observed,input,Number _,Number _]) =
            if kind = side_name side andalso observed = digit andalso matches side digit input
            then () else error "Boundary reader has a foreign source or ordering"
        | reader _ = error "Malformed boundary reader"
      val _ = if length readers = length expected then List.app reader (expected ~~ readers)
        else error "Boundary proposal requires exactly sixteen ordered heads"
      val boundary = #boundary (Source.prepare local_ctxt entry_guard graph)
      fun issue limit masks side digit =
        let
          val selected = (case find_first (fn ({side=kind,digit=a,...}: head) =>
              kind = side andalso a = digit) heads of SOME found => found
            | NONE => error "Boundary head is not admitted")
          val result = boundary limit (#control selected) masks side digit
        in {head=selected,guard=masks,proof= #proof result,issued= #issued result,
          splits= #splits result,reused= #reused result,source_work= #source_work result} end
    in {graph=graph,context=local_ctxt,heads=heads,issue=issue} end
end
