(* A single named, typed proposal arena is shared by independently checked
   source and recurrence batches. Publication itself proves no source claim. *)
structure Comma_CRT_Arena_Publisher =
struct
  open Comma_CRT_Proposals
  structure Batch = Comma_CRT_Guard_Batch
  type publication = {control: node Inttab.table, summary: node Inttab.table,
    roots: Batch.root list, representatives: thm}

  fun read_pinned max_bytes path digest =
    let
      val _ = if max_bytes > 0 then () else error "CRT input requires a byte budget"
      val bytes = File_Stream.open_input (Bytes.read_stream (max_bytes + 1)) path
      val _ = if Bytes.size bytes <= max_bytes then () else error "CRT input exceeds its byte budget"
      val input = Bytes.content bytes
      val _ = if Message_Digest.rep (SHA256.digest input) = digest then ()
        else error "CRT input digest mismatch"
    in XML.parse input end

  fun document sort tree =
    let
      val (schema,fields) = (case sort of
          Control => ("comma-crt-source-control-dag-v1",["bindings","domains","nodes","roots","schema"])
        | Summary => ("comma-crt-summary-recurrence-dag-v1",["domains","nodes","roots","schema"])
        | Selector => error "CRT arena has a foreign root type")
      val table = (case decode tree of Object value => value | _ => error "CRT input is not an object")
      val _ = if eq_set (op =) (Symtab.keys table,fields) then ()
        else error "CRT input fields differ from the typed schema"
      val _ = (case field "schema" table of String value => if value = schema then ()
          else error "CRT input schema mismatch" | _ => error "Malformed CRT schema")
      val _ = (case field "domains" table of Items [Number 4,Number 3,Number 7,Number 11] => ()
        | _ => error "CRT input clock domains differ")
      val rows = (case field "nodes" table of Items value => value | _ => error "Malformed CRT nodes")
      fun root (Items [Number offset,Number id]) = (offset,id)
        | root _ = error "Malformed CRT representative"
      val roots = (case field "roots" table of Items value => map root value
        | _ => error "Malformed CRT representatives")
      val _ = if length roots = 46 andalso length (distinct (op =) (map fst roots)) = 46
        then () else error "CRT arena requires 46 distinct representatives"
      val _ = (case sort of Control => (case field "bindings" table of Items _ => ()
          | _ => error "Malformed CRT source bindings") | _ => ())
    in (rows,roots) end

  fun publish lthy max_nodes max_guards control_tree summary_tree guard_sets =
    let
      val _ = if max_nodes > 0 andalso max_guards > 0 then ()
        else error "CRT publication requires positive limits"
      val (control_rows,control_roots) = document Control control_tree
      val (summary_rows,summary_roots) = document Summary summary_tree
      val _ = if map fst control_roots = map fst summary_roots then ()
        else error "CRT control and summary representatives differ"
      val _ = if length control_rows <= max_nodes andalso length summary_rows <= max_nodes
        then () else error "CRT publication exceeds node budget"
      val _ = if map fst guard_sets = map fst control_roots andalso
          fold (fn (_,guards) => fn n => length guards + n) guard_sets 0 <= max_guards
        then () else error "CRT guard association or budget differs"
      val _ = List.app (fn (_,guards) =>
        if null guards then error "CRT representative has no guards"
        else List.app (fn guard => ignore (Comma_CRT_Guarded_Cofactor.guard guard)) guards) guard_sets
      val (control,lthy1) = Comma_CRT_Published_Proposals.materialize_definitions lthy max_nodes control_rows
      val (summary,lthy2) = Comma_CRT_Published_Proposals.materialize_definitions lthy1 max_nodes summary_rows
      fun declare (((offset,c),(_,s)),(_,guards)): Batch.root =
        let
          val _ = if #kind (get control c) = Control andalso #kind (get summary s) = Summary
            then () else error "CRT representative has a foreign reader type"
        in {offset=offset,control=c,summary=s,guards=guards} end
      val roots = map declare (control_roots ~~ summary_roots ~~ guard_sets)
      val ctxt = Local_Theory.target_of lthy2
      val representatives = Comma_CRT_Receipt_Interface.representatives ctxt roots
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "CRT arena representative coverage" [representatives]
      val _ = if null (Thm_Deps.all_oracles [representatives]) andalso
          not (Thm_Deps.has_skip_proof [representatives]) then ()
        else error "CRT arena representative coverage depends on an oracle or skip"
    in ({control=control,summary=summary,roots=roots,representatives=representatives}: publication,lthy2) end

  fun prepare ctxt ({control,summary,roots,...}: publication) =
    Comma_CRT_Guard_Batch.prepare ctxt control summary roots

  type source_receipt = {offset: int, guards: int list list, representative: thm,
    proofs: thm list, used: int}
  type recurrence_receipt = {offset: int, guards: int list list, proofs: thm list, used: int}

  fun sources ctxt ({control,roots,...}: publication) =
    let
      val check = Comma_CRT_Source_Partition.make ctxt (Comma_CRT_Entry_Guard.prepare ctxt) control
      fun issue limit offset =
        let
          val _ = if limit > 0 then () else error "CRT source batch requires positive budget"
          val root = (case find_first (fn (r: Batch.root) => #offset r = offset) roots of
              SOME r => r | NONE => error "CRT source batch names a foreign representative")
          val left = Unsynchronized.ref limit
          fun one guard =
            let
              val {proof,issued,...} = check (!left) (#control root) guard offset
              val _ = if issued <= !left then left := !left - issued
                else error "CRT source batch exceeds its budget"
            in proof end
          val representative = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop
            (HOLogic.mk_mem (nat offset,@{term "set comma_offset_representatives"})))
            (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps
              @{thms comma_offset_representatives_def})) 1)
          val proofs = map one (#guards root)
        in {offset=offset,guards= #guards root,representative=representative,
          proofs=proofs,used=limit - !left}: source_receipt end
    in issue end

  fun recurrences ctxt ({control,summary,roots,...}: publication) =
    let
      val regions = map (fn (r: Batch.root) => (#offset r,#guards r)) roots
      val receivers = map (fn (r: Batch.root) => (#offset r,#summary r)) roots
      val check = Comma_CRT_Synchronized_Replay.make_batched_guards regions ctxt control summary
      fun issue limit offset =
        let
          val _ = if limit > 0 then () else error "CRT recurrence batch requires positive budget"
          val root = (case find_first (fn (r: Batch.root) => #offset r = offset) roots of
              SOME r => r | NONE => error "CRT recurrence batch names a foreign representative")
          val {proofs,issued,receiving,closure,...} =
            check limit (#guards root) (#control root) (#summary root) receivers
          val used = issued + receiving + closure
          val _ = if used <= limit andalso length proofs = length (#guards root) then ()
            else error "CRT recurrence batch exceeds its budget or loses a guard"
        in {offset=offset,guards= #guards root,proofs=proofs,used=used}: recurrence_receipt end
    in issue end

  fun combine ({offset,guards,representative,proofs=source,...}: source_receipt)
      ({offset=other,guards=other_guards,proofs=recurrence,...}: recurrence_receipt): Batch.receipt =
    if offset = other andalso guards = other_guards andalso not (null guards) andalso
        length guards = length source andalso length guards = length recurrence
    then {offset=offset,guards=guards,representative=representative,
      source=source,recurrence=recurrence}
    else error "CRT source and recurrence batch receipts differ"
end

structure Comma_CRT_Arena_Registry = Theory_Data
(
  type T = Comma_CRT_Arena_Publisher.publication option
  val empty = NONE
  fun merge (NONE,x) = x
    | merge (x,NONE) = x
    | merge (SOME a,SOME b) =
        let
          fun same other (id,node: Comma_CRT_Proposals.node) =
            (case Inttab.lookup other id of SOME (right: Comma_CRT_Proposals.node) =>
                #kind node = #kind right andalso
                Thm.term_of (#read node) aconv Thm.term_of (#read right)
              | NONE => false)
          fun equal left right = Inttab.size left = Inttab.size right andalso
            List.all (same right) (Inttab.dest left)
        in if #roots a = #roots b andalso equal (#control a) (#control b) andalso
            equal (#summary a) (#summary b) then SOME a
          else error "Cannot merge different CRT arena publications" end
)

structure Comma_CRT_Arena_Registration =
struct
  fun publish lthy max_nodes max_guards control_tree summary_tree guards =
    let
      val (publication,updated) = Comma_CRT_Arena_Publisher.publish lthy
        max_nodes max_guards control_tree summary_tree guards
      fun install NONE = SOME publication
        | install (SOME _) = error "A CRT arena is already registered in this theory"
    in Local_Theory.background_theory (Comma_CRT_Arena_Registry.map install) updated end
end
