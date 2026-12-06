(* Untrusted structural hints only. The caller must prove every local cofactor
   equation against its authenticated source and successor obligations. *)
structure Comma_CRT_Cofactor_Hints =
struct
  open Comma_CRT_Proposals

  datatype close_kind = Identity | Terminal
  datatype hint = Close of close_kind | Split of int * (int * int) list
  datatype source = Entry of int * int * int | Summary of int
  datatype demand = Entries of (int * int * int) list | Summaries of int list
  type limits = {xml_nodes: int, xml_chars: int, xml_depth: int,
    nodes: int, edges: int, roots: int}
  type hints = {nodes: hint Inttab.table, roots: (source * int) list}

  (* Bound the tree before recursively decoding it. XML.parse itself is owned
     by the caller, which must also limit the bytes read from the file. *)
  fun bound_tree ({xml_nodes,xml_chars,xml_depth,...}: limits) tree =
    let
      val count = Unsynchronized.ref 0
      val chars = Unsynchronized.ref 0
      fun charge r n limit =
        if n < 0 orelse !r > limit - n then error "CRT hint XML exceeds its budget"
        else r := !r + n
      fun visit depth (XML.Text s) =
            (if depth <= xml_depth then () else error "CRT hint XML is too deep";
             charge count 1 xml_nodes; charge chars (size s) xml_chars)
        | visit depth (XML.Elem ((name,attrs),children)) =
            (if depth <= xml_depth then () else error "CRT hint XML is too deep";
             charge count 1 xml_nodes; charge chars (size name) xml_chars;
             List.app (fn (a,b) => (charge chars (size a) xml_chars;
               charge chars (size b) xml_chars)) attrs;
             List.app (visit (depth + 1)) children)
    in visit 0 tree end

  fun document (limits: limits) demand tree: hints =
    let
      val _ = bound_tree limits tree
      val table = (case decode tree of Object t => t | _ => error "CRT hints are not an object")
      val fields = ["control_sha256","counters","domains","kind","nodes","roots",
        "schema","summary_sha256"]
      val _ = if eq_set (op =) (Symtab.keys table, fields) then ()
        else error "CRT hint fields differ from the supported schema"
      val _ = (case field "schema" table of String "comma-crt-cofactor-hints-v1" => ()
        | _ => error "CRT hint schema is unsupported")
      val _ = (case field "domains" table of
          Items [Number 4,Number 3,Number 7,Number 11] => ()
        | _ => error "CRT hint domains differ")
      val _ = (case (demand,field "kind" table) of
          (Entries _,String "entry") => () | (Summaries _,String "summary") => ()
        | _ => error "CRT hint kind differs from its demand")
      (* These fields are descriptive and do not authenticate a proposal. *)
      val _ = (case (field "control_sha256" table,field "summary_sha256" table,
          field "counters" table) of (String _,String _,Object _) => ()
        | _ => error "CRT hint metadata is malformed")
      val rows = (case field "nodes" table of Items xs => xs
        | _ => error "CRT hint nodes are malformed")
      val _ = if not (null rows) andalso length rows <= #nodes limits then ()
        else error "CRT hint node budget exceeded or graph empty"
      val edge_count = Unsynchronized.ref 0
      fun prior nodes child = (case Inttab.lookup nodes child of SOME n => n
        | NONE => error "CRT hint edge is not topological")
      fun bit n = IntInf.<< (1,Word.fromInt n)
      fun add (id,row) nodes =
        let
          val node = (case row of
              Items [String "close",String "identity"] => Close Identity
            | Items [String "close",String "terminal"] => Close Terminal
            | Items [String "split",Number axis,Items edges] =>
                let
                  val _ = if axis < length domains then () else error "CRT hint axis is invalid"
                  val _ = if length edges <= #edges limits - !edge_count then
                    edge_count := !edge_count + length edges else error "CRT hint edge budget exceeded"
                  val full = bit (nth domains axis) - 1
                  fun edge (Items [Number mask,Number child]) (seen,previous,rev_edges) =
                        let
                          val m = IntInf.fromInt mask
                          val _ = if m > 0 andalso m <= full andalso mask > previous andalso
                              IntInf.andb (seen,m) = 0 then ()
                            else error "CRT hint masks are empty, unordered or overlapping"
                          val _ = (case prior nodes child of Split (next,_) =>
                              if axis < next then () else error "CRT hint axis does not advance"
                            | Close _ => ())
                        in (IntInf.orb (seen,m),mask,(mask,child)::rev_edges) end
                    | edge _ _ = error "CRT hint edge is malformed"
                  val (covered,_,rev_edges) = fold edge edges (0,0,[])
                  val _ = if covered = full then () else error "CRT hint split is incomplete"
                in Split (axis,rev rev_edges) end
            | _ => error "CRT hint node is malformed")
        in Inttab.update_new (id,node) nodes end
      val nodes = fold_index add rows Inttab.empty
      fun root (Items [Items [String "entry",Number sector,Number shift,Number offset],Number id]) =
            (Entry (sector,shift,offset),id)
        | root (Items [Number offset,Number id]) = (Summary offset,id)
        | root _ = error "CRT hint root is malformed"
      val declarations = (case field "roots" table of Items xs => xs
        | _ => error "CRT hint roots are malformed")
      val _ = if length declarations <= #roots limits then () else error "CRT hint root budget exceeded"
      val roots = map root declarations
      val expected = (case demand of Entries xs => map Entry xs | Summaries xs => map Summary xs)
      val _ = if not (null expected) andalso map fst roots = expected then ()
        else error "CRT hint roots do not match a nonempty source order"
      val _ = List.app (fn (_,id) => ignore (prior nodes id)) roots
    in {nodes=nodes,roots=roots} end
end
