(* Check each actual boundary-head output against the typed source Control
   and the 46 named receiving summaries. IDs below are local graph references,
   not semantic action keys. The kernel checks every terminal and cofactor. *)
structure Comma_CRT_Future_Head_Outcomes =
struct
  open Comma_CRT_Proposals
  structure Head = Comma_CRT_Boundary_Head_Adapter
  structure Source = Comma_CRT_Source_Partition
  structure Batch = Comma_CRT_Guard_Batch
  structure Replay = Comma_CRT_Synchronized_Replay
  structure Consumer = Comma_CRT_Summary_Region_Consumer

  fun side_name Source.North = "N" | side_name Source.Zero = "Z"

  type checked_output = {graph: node Inttab.table, root: int, proof: thm}

  structure Published = Theory_Data
  (
    type T = checked_output Symtab.table
    val empty = Symtab.empty
    fun merge (left,right) = Symtab.merge
      (fn (a: checked_output,b: checked_output) =>
        #root a = #root b andalso
        Thm.eq_thm_prop (#proof a,#proof b)) (left,right)
  )

  fun head_key side digit = side_name side ^ Int.toString digit

  fun require thy side digit =
    (case Symtab.lookup (Published.get thy) (head_key side digit) of
      SOME output => output | NONE => error "Missing checked Future head output arena")

  fun outcome_roots proposal (heads: Head.head list) demands =
    let
      val fields = (case proposal of Object value => value
        | _ => error "Future outcomes need a typed proposal")
      val rows = (case field "readers" fields of Items value => value
        | _ => error "Future outcome readers are missing")
      val declarations = (case field "nodes" fields of Items value => Vector.fromList value
        | _ => error "Future outcome decision graph is missing")
      val _ = if length heads = 16 andalso length rows = 16 then ()
        else error "Future outcome scope must contain exactly sixteen heads"
      fun one (({side,digit,...}: Head.head),
          Items [String kind,Number n,chart,Number outcome,Number _]) =
            if kind = side_name side andalso n = digit andalso Head.matches side digit chart
            then outcome else error "Future outcome reader has a foreign boundary source"
        | one _ = error "Malformed Future outcome reader"
      val indexed = heads ~~ rows
      val _ = if not (null demands) andalso length (distinct (op =) demands) = length demands
        then () else error "Future outcome scope requires distinct admitted heads"
      fun select key =
        (case find_first (fn (row,_) => key = (#side row,#digit row)) indexed of
          SOME pair => (fst pair,one pair)
        | NONE => error "Future outcome scope contains an unregistered head")
      val originals = map select demands
      val reached = Unsynchronized.ref Intset.empty
      fun visit id =
        if Intset.member (!reached) id then () else
          let
            val _ = if 0 <= id andalso id < Vector.length declarations then ()
              else error "Future outcome reader references a foreign node"
            val _ = reached := Intset.insert id (!reached)
            val children = (case Vector.sub (declarations,id) of
                Items [String "branch",Number _,Items edges] => map (fn
                    Items [Number _,Number child] => if child < id then child
                      else error "Future outcome reader is not topological"
                  | _ => error "Malformed Future outcome edge") edges
              | Items [String "summary",Number _,Number _] => []
              | _ => error "Future outcome reader contains a foreign terminal")
          in List.app visit children end
      val _ = List.app (visit o snd) originals
      val indices = sort int_ord (Intset.dest (!reached))
      val remap = fold_index (fn (n,id) => Inttab.update_new (id,n)) indices Inttab.empty
      fun mapped id = (case Inttab.lookup remap id of SOME n => n
        | NONE => error "Future outcome dropped a reachable child")
      fun rebuild id = (case Vector.sub (declarations,id) of
          Items [String "branch",Number axis,Items edges] =>
            Items [String "branch",Number axis,Items (map (fn
                Items [Number mask,Number child] => Items [Number mask,Number (mapped child)]
              | _ => error "Malformed Future outcome edge") edges)]
        | row => row)
    in (map rebuild indices,map (apsnd mapped) originals) end

  (* Preserve original cterms and lazy defining equations while renumbering
     graph edges; both arenas must occupy disjoint local index ranges. *)
  fun append_graph first second =
    let
      val offset = Inttab.fold (fn (id,_) => fn bound => Int.max (id+1,bound)) first 0
      fun renumber (id,{kind,shape,read,definition,...}: node) table =
        let
          val shape' = (case shape of Literal value => Literal value
            | Decision (axis,edges) => Decision (axis,map (fn (mask,child) => (mask,child+offset)) edges))
          val key = id+offset
          val _ = if Inttab.defined table key then error "Future outcome graph overlaps receiver IDs" else ()
        in Inttab.update_new (key,{id=key,kind=kind,shape=shape',read=read,definition=definition}: node) table end
      val joined = Inttab.fold renumber second first
    in (joined,offset) end

  fun issue demands lthy =
    let
      fun stage label = Comma_Proof_Profile.report ("CRT future head output stage=" ^ label)
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val {graph=control,heads} = Comma_CRT_Future_Head_Registry.require thy
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
      val publication = (case Comma_CRT_Arena_Registry.get thy of SOME value => value
        | NONE => error "Missing checked CRT receiving arena")
      val {summary,roots,...} = publication
      val _ = stage "select-outcome-roots"
      val (declarations,head_roots) = outcome_roots proposal heads demands
      val _ = stage "publish-outcome-readers"
      val (outputs,registered) =
        Comma_CRT_Published_Proposals.materialize_definitions lthy 10000 declarations
      val local_ctxt = Local_Theory.target_of registered
      val _ = List.app (fn id => if #kind (get outputs id) = Summary then ()
        else error "Future outcome root is not a Summary reader") (map snd head_roots)
      val _ = stage "bind-summary-receivers"
      val (joined,offset) = append_graph outputs summary
      val receivers = map (fn ({offset=y,summary=id,...}: Batch.root) => (y,id+offset)) roots
      val _ = if map fst receivers = Replay.representative_offsets then ()
        else error "Future outcome receivers differ from the checked 46 roots"
      val check = Replay.make_full_guards local_ctxt control joined
      val {summary=underlying,summaries=receiving,...} =
        Consumer.functions (#control publication) summary roots
      val clock = Free ("crt_clock",clockT)
      val covered = Comma_CRT_Reader_Coverage.make local_ctxt outputs (Inttab.size outputs)
      fun one (({side,digit,control=id}: Head.head),output) =
        let
          val head_label = (case side of Comma_CRT_Source_Partition.North => "N"
            | Comma_CRT_Source_Partition.Zero => "Z") ^ Int.toString digit
          fun now () = Time.now ()
          fun elapsed start = LargeInt.toString (Time.toMilliseconds (Time.- (now (),start)))
          val before_compare = now ()
          val _ = Comma_Proof_Profile.report ("CRT Future outcome start " ^ head_label)
          val result = check 20000 [Replay.full] id output receivers
          val _ = Comma_Proof_Profile.report ("CRT Future outcome comparison " ^ head_label ^
            " work=" ^ Int.toString (#issued result + #receiving result + #closure result) ^
            " elapsed_ms=" ^ elapsed before_compare)
          val proof = (case #proofs result of [fact] => fact
            | _ => error "Future outcome comparison lost its full clock guard")
          val view = proof RS @{thm conjunct1}
          val (view_head,arguments) = Term.strip_comb (HOLogic.dest_Trueprop (Thm.concl_of view))
          val output_term = Thm.term_of (#read (get outputs output))
          val control_term = Thm.term_of (#read (get control id))
          val _ = if view_head = @{term comma_crt_summary_indexed_view} andalso
              length arguments = 4 andalso hd arguments aconv control_term andalso
              nth arguments 1 aconv output_term andalso nth arguments 2 aconv receiving then ()
            else error "Future outcome view uses foreign source, output, or receiving graph"
          val goal = @{term "\<lambda>control output summary clock.
            output clock = (case control clock of None \<Rightarrow> None
              | Some action \<Rightarrow> comma_crt_boundary_summary summary clock action)"} $
                control_term $ output_term $ underlying $ clock |> Envir.beta_norm |> HOLogic.mk_Trueprop
          val guard = HOLogic.mk_Trueprop (HOLogic.mk_mem
            (clock,@{term comma_crt_box} $ Comma_CRT_Guarded_Cofactor.guard Replay.full))
          val _ = stage "check-head-output-presence"
          val head_presence = covered output
          val _ = stage "prove-source-output-equality"
          val readout = Goal.prove local_ctxt ["crt_clock"] [guard] goal
            (fn {context,prems} =>
              let
                val local_view = view OF prems
                val admitted = @{thm comma_crt_full_box_admitted[THEN iffD1]} OF prems
                val output_present = head_presence OF [admitted]
                val bindings = [("control",control_term),("output",output_term),
                  ("receiving",receiving),("clock",clock),("fallback",Consumer.default_summary)]
                val rule = Drule.infer_instantiate context
                  (map (fn (name,t) => ((name,0),Thm.cterm_of context t)) bindings)
                  @{thm comma_crt_head_outcome_named}
              in resolve_tac context [rule OF [local_view,output_present]] 1 end)
          val _ = Comma_Proof_Dependency_Audit.require_native_clean local_ctxt
            "Future head exact receiving outcome" [readout]
        in (proof,readout) end
      val receipts = map one head_roots
      fun bind ((({side,digit,...}: Head.head),root),(_,proof)) =
        Symtab.update_new (head_key side digit,{graph=outputs,root=root,proof=proof}: checked_output)
      val published = Local_Theory.background_theory
        (Published.map (fold bind (head_roots ~~ receipts))) registered
    in (receipts,published) end
end
