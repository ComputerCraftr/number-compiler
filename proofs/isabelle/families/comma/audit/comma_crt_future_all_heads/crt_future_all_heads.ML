(* One named source arena for the sixteen physical boundary heads. *)
structure Comma_CRT_Future_Head_Registry =
struct
  type publication = {graph: Comma_CRT_Proposals.node Inttab.table,
    heads: Comma_CRT_Boundary_Head_Adapter.head list}
  structure Data = Theory_Data
  (
    type T = publication option
    val empty = NONE
    fun merge (NONE,right) = right
      | merge (left,NONE) = left
      | merge (SOME left,SOME right) =
          let
            fun same other (id,node: Comma_CRT_Proposals.node) =
              (case Inttab.lookup other id of SOME (peer: Comma_CRT_Proposals.node) =>
                #kind node = #kind peer andalso Thm.term_of (#read node) aconv Thm.term_of (#read peer)
              | NONE => false)
          in if #heads left = #heads right andalso
              Inttab.size (#graph left) = Inttab.size (#graph right) andalso
              List.all (same (#graph right)) (Inttab.dest (#graph left))
            then SOME left else error "Cannot merge different CRT physical head arenas" end
  )
  fun require thy = (case Data.get thy of SOME arena => arena
    | NONE => error "Missing CRT physical head arena")
  fun put arena = Data.map (fn NONE => SOME arena
    | SOME _ => error "CRT physical head arena is already published")
end

structure Comma_CRT_Future_All_Heads =
struct
  structure Adapter = Comma_CRT_Boundary_Head_Adapter
  structure Source = Comma_CRT_Source_Partition
  structure Published = Comma_CRT_Published_Proposals
  val head_limit = 250

  fun publish_arena lthy =
    let
      val started = Time.now ()
      val ctxt = Local_Theory.target_of lthy
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require (Proof_Context.theory_of ctxt)
      val prepared = Comma_CRT_Entry_Guard.prepare ctxt
      (* The existing adapter owns all head/schema checks. Its local graph is
         discarded after extracting the typed IDs; the published graph below
         uses the identical inert source-node declarations. *)
      fun head_metadata () = #heads (Adapter.prepare ctxt prepared 10000 proposal)
      val heads = head_metadata ()
      val top = (case proposal of Comma_CRT_Proposals.Object fields => fields
        | _ => error "CRT head proposal is not an object")
      val source = (case Comma_CRT_Proposals.field "source_control" top of
          Comma_CRT_Proposals.Object fields => fields | _ => error "Missing CRT head source")
      val nodes = (case Comma_CRT_Proposals.field "nodes" source of
          Comma_CRT_Proposals.Items rows => rows | _ => error "Malformed CRT head source nodes")
      val (graph,updated) = Published.materialize_definitions lthy 10000 nodes
      val named_ctxt = Local_Theory.target_of updated
      val boundary = #boundary (Source.prepare named_ctxt prepared graph)
      val north3 = (case find_first (fn ({side,digit,...}: Adapter.head) =>
          side = Source.North andalso digit = 3) heads of SOME item => item
        | NONE => error "Missing N3 physical head")
      val narrow = [4,2,8,1024]
      val checked = boundary head_limit (#control north3) narrow Source.North 3
      fun refuse label work = (case Exn.capture work () of Exn.Exn (ERROR _) => ()
        | _ => error ("Named CRT head arena accepted " ^ label))
      val _ = refuse "an empty guard" (fn () =>
        boundary head_limit (#control north3) [0,2,8,1024] Source.North 3)
      val _ = refuse "the N3 reader at the Z5 source" (fn () =>
        boundary head_limit (#control north3) narrow Source.Zero 5)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean named_ctxt
        "named physical head fixture" [#proof checked]
      val arena = {graph=graph,heads=heads}: Comma_CRT_Future_Head_Registry.publication
      val _ = writeln ("CRT physical head named arena nodes=" ^ Int.toString (Inttab.size (#graph arena)) ^
        " setup_ms=" ^ LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (),started))))
    in Local_Theory.background_theory (Comma_CRT_Future_Head_Registry.put arena) updated end
end
