(* Decode a data-only proposal into ordered, typed Isabelle terms. Source and
   recurrence proofs remain separate from this structural admission. *)
structure Comma_CRT_Proposals =
struct
  datatype value = Number of int | String of string | Items of value list |
    Object of value Symtab.table
  datatype kind = Selector | Control | Summary
  datatype shape = Literal of term | Decision of int * (int * int) list
  type node = {id: int, kind: kind, shape: shape, read: cterm}
  val domains = [4, 3, 7, 11]

  fun decimal input =
    (case Int.fromString input of
      SOME n => if n >= 0 andalso Int.toString n = input then n
        else error "CRT receipt integer is not canonical"
    | NONE => error "CRT receipt integer is malformed")

  fun decode (XML.Elem (("int", []), [XML.Text s])) = Number (decimal s)
    | decode (XML.Elem (("string", []), [XML.Text s])) = String s
    | decode (XML.Elem (("array", []), children)) = Items (map decode children)
    | decode (XML.Elem (("object", []), fields)) =
        let
          fun add (XML.Elem (("field", [("name", name)]), [child])) table =
                Symtab.update_new (name, decode child) table
            | add _ _ = error "CRT receipt field is malformed"
        in Object (fold add fields Symtab.empty) end
    | decode _ = error "Unexpected XML shape in CRT receipt"

  fun nat n = if n >= 0 then HOLogic.mk_number @{typ nat} n
    else error "CRT proposal has a negative natural number"
  val clockT = @{typ comma_summary_clock}
  fun label_type Selector = @{typ nat}
    | label_type Control = @{typ comma_summary_control}
    | label_type Summary = @{typ "nat \<times> comma_decade_terminal"}
  fun read_type sort = clockT --> Type (@{type_name option}, [label_type sort])

  fun terminal 0 = @{term Comma_Terminal_Landmine}
    | terminal n = if 2 <= n andalso n <= 9
        then @{term Comma_Terminal_Fork} $ nat n
        else error "CRT terminal label is outside the physical alphabet"

  fun leaf [String "residue", Number residue] = (Selector, nat residue)
    | leaf [String "stop", Number label] = (Control, @{term Comma_Summary_Stop} $ terminal label)
    | leaf [String "cross", Number offset] =
        if offset <= 90 then (Control, @{term Comma_Summary_Cross} $ nat offset)
        else error "CRT crossing offset is outside the source rectangle"
    | leaf [String "summary", Number height, Number label] =
        (Summary, HOLogic.mk_prod (nat height, terminal label))
    | leaf _ = error "CRT leaf is malformed"

  fun get rows index =
    (case Inttab.lookup rows index of SOME node => node
      | NONE => error "CRT edge does not point to an admitted prior node")

  fun materialize ctxt max_nodes declarations =
    let
      val _ = if length declarations <= max_nodes then ()
        else error "CRT receipt exceeds the decision node budget"
      fun ct t = Thm.cterm_of ctxt t
      val clock = ct (Free ("clock", clockT))
      fun optionT sort = Type (@{type_name option}, [label_type sort])
      fun constant_read (sort, payload) =
        let val some = ct (Const (@{const_name Some}, label_type sort --> optionT sort))
        in Thm.lambda clock (Thm.apply some (ct payload)) end

      fun bit index = IntInf.<< (1, Word.fromInt index)
      fun admitted_mask domain bits =
        if bits > 0 andalso bits < bit domain then ()
        else error "CRT branch mask falls outside its clock coordinate"
      fun select_residues domain bits =
        filter (fn index => IntInf.andb (bits, bit index) <> 0) (0 upto (domain - 1))
      fun add_edge axis domain rows declaration (covered, seen, edges) =
        (case declaration of
          Items [Number bit_pattern, Number child] =>
            let
              val bits = IntInf.fromInt bit_pattern
              val _ = admitted_mask domain bits
              val _ = if IntInf.andb (covered,bits) = 0 andalso
                  not (Intset.member seen child) then ()
                else error "CRT branch has overlapping masks or an unmerged child"
              val child_node: node = get rows child
              val _ = (case #shape child_node of
                  Decision (first,_) => if axis < first then () else error "CRT child reopens an axis"
                | Literal _ => ())
            in (IntInf.orb (covered,bits), Intset.insert child seen,
              (bit_pattern,child,child_node) :: edges) end
        | _ => error "CRT branch edge is malformed")

      fun choose axis domain sort entries =
        let
          val maskT = HOLogic.mk_setT @{typ nat}
          val pairT = HOLogic.mk_prodT (maskT, read_type sort)
          val casesT = HOLogic.listT pairT
          val empty_cases = ct (Const (@{const_name Nil}, casesT))
          val cons = ct (Const (@{const_name Cons}, pairT --> casesT --> casesT))
          val pair = ct (Const (@{const_name Pair}, maskT --> read_type sort --> pairT))
          val dispatch = ct (Const (@{const_name comma_crt_choose},
              @{typ nat} --> casesT --> read_type sort))
          fun prepend (bits, _, child: node) tail =
            let
              val _ = if #kind child = sort then () else error "CRT branch mixes output types"
              val residues = ct (HOLogic.mk_set @{typ nat} (map nat (select_residues domain (IntInf.fromInt bits))))
              val entry = Thm.apply (Thm.apply pair residues) (#read child)
            in Thm.apply (Thm.apply cons entry) tail end
        in Thm.apply (Thm.apply dispatch (ct (nat axis))) (fold_rev prepend entries empty_cases) end

      fun add (index, declaration) rows =
        let
          val node = (case declaration of
            Items (String "branch" :: Number axis :: [Items edges]) =>
              let
                val _ = if 0 <= axis andalso axis < length domains then ()
                  else error "CRT decision names a foreign axis"
                val _ = if length edges >= 2 then () else error "CRT decision has no genuine split"
                val domain = nth domains axis
                val (covered, _, reversed) =
                  fold (add_edge axis domain rows) edges (0, Intset.empty, [])
                val _ = if covered = bit domain - 1 then ()
                  else error "CRT decisions omit part of the clock coordinate"
                val entries = rev reversed
                val (_,_,first) = hd entries
                val sort = #kind first
                val links = map (fn (bits,id,_) => (bits,id)) entries
              in {id=index,kind=sort,shape=Decision (axis,links),read=choose axis domain sort entries}: node end
          | Items label =>
              let val (sort, payload) = leaf label
              in {id=index,kind=sort,shape=Literal payload,read=constant_read (sort,payload)}: node end
          | _ => error "CRT decision is malformed")
        in Inttab.update_new (index,node) rows end
    in fold_index add declarations Inttab.empty end

  type proposal = {roots: (int * node) list, nodes: node Inttab.table, bindings: value list}

  fun field name table =
    (case Symtab.lookup table name of SOME result => result
      | NONE => error ("Missing CRT proposal field " ^ name))

  fun document ctxt max_nodes sort tree: proposal =
    let
      val (schema, fields) = (case sort of
          Control => ("comma-crt-source-control-dag-v1", ["bindings","domains","nodes","roots","schema"])
        | Summary => ("comma-crt-summary-recurrence-dag-v1", ["domains","nodes","roots","schema"])
        | Selector => error "Selector roots belong to a source control proposal")
      val table = (case decode tree of Object fields => fields
        | _ => error "CRT proposal has no document object")
      val _ = if eq_set (op =) (Symtab.keys table, fields) then () else error "CRT proposal fields do not match"
      val String declared = field "schema" table
      val _ = if declared = schema then () else error "CRT proposal schema differs from its demand"
      val _ = (case field "domains" table of Items [Number 4,Number 3,Number 7,Number 11] => ()
        | _ => error "CRT proposal clock coordinates differ")
      val Items rows = field "nodes" table
      val nodes = materialize ctxt max_nodes rows
      fun root (Items [Number offset,Number id]) =
            let val node: node = get nodes id in
              if offset <= 90 andalso #kind node = sort then (offset,node)
              else error "CRT root has a foreign coordinate or output type"
            end
        | root _ = error "Malformed CRT proposal root"
      val Items declared_roots = field "roots" table
      val roots = map root declared_roots
      val _ = if length roots = 46 andalso length (distinct (op =) (map fst roots)) = 46 then ()
        else error "CRT proposal does not contain 46 distinct source roots"
      val bindings = (case sort of Control => (case field "bindings" table of
          Items rows => rows | _ => error "Malformed CRT chart binding list") | _ => [])
    in {roots=roots,nodes=nodes,bindings=bindings} end
end
