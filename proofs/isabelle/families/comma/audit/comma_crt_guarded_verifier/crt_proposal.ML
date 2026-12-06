(* Decode a data-only proposal into ordered, typed Isabelle terms. Source and
   recurrence proofs remain separate from this structural admission. *)
structure Comma_CRT_Proposals =
struct
  datatype value = Number of int | String of string | Items of value list |
    Object of value Symtab.table
  datatype kind = Selector | Control | Summary
  datatype shape = Literal of term | Decision of int * (int * int) list
  type node = {id: int, kind: kind, shape: shape, read: cterm, definition: thm Lazy.lazy option}

  fun body ({read,definition,...}: node) =
    (case definition of SOME equation => Thm.rhs_of (Lazy.force equation) | NONE => read)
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

  fun build_choice ctxt axis sort entries =
    let
      val ct = Thm.cterm_of ctxt
      val domain = nth domains axis
      fun select_residues bits =
        filter (fn index => IntInf.andb (bits,IntInf.<< (1,Word.fromInt index)) <> 0)
          (0 upto (domain-1))
      fun optionT sort = Type (@{type_name option}, [label_type sort])
    in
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
              val residues = ct (HOLogic.mk_set @{typ nat} (map nat (select_residues (IntInf.fromInt bits))))
              val entry = Thm.apply (Thm.apply pair residues) (#read child)
            in Thm.apply (Thm.apply cons entry) tail end
        in Thm.apply (Thm.apply dispatch (ct (nat axis))) (fold_rev prepend entries empty_cases) end
    end

  fun materialize_in compact ctxt max_nodes declarations =
    let
      val _ = if length declarations <= max_nodes then ()
        else error "CRT receipt exceeds the decision node budget"
      fun clock ct = ct (Free ("clock", clockT))
      fun optionT sort = Type (@{type_name option}, [label_type sort])
      fun constant_read ct (sort, payload) =
        let val some = ct (Const (@{const_name Some}, label_type sort --> optionT sort))
        in Thm.lambda (clock ct) (Thm.apply some (ct payload)) end

      fun bit index = IntInf.<< (1, Word.fromInt index)
      fun admitted_mask domain bits =
        if bits > 0 andalso bits < bit domain then ()
        else error "CRT branch mask falls outside its clock coordinate"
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

      (* A compact reader names exactly one ordered decision. Its definition is
         a local kernel equality, expanded only when that decision is selected
         or the checked result leaves this context. *)
      fun bind index sort read local_ctxt =
        if not compact then ((read,NONE),local_ctxt)
        else
          let
            val prefix = (case sort of Selector => "crt_selector" | Control => "crt_control"
              | Summary => "crt_summary")
            val name = Binding.name (prefix ^ Int.toString index)
            val ([(alias,(_,equation))],defined) = Local_Defs.define
              [((name,NoSyn),((Binding.empty,[]),Thm.term_of read))] local_ctxt
          in ((Thm.cterm_of defined alias,SOME (Lazy.value equation)),defined) end

      fun add (index, declaration) (rows,local_ctxt) =
        let
          val ct = Thm.cterm_of local_ctxt
          val (sort,shape,body) = (case declaration of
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
              in (sort,Decision (axis,links),build_choice local_ctxt axis sort entries) end
          | Items label =>
              let val (sort,payload) = leaf label
              in (sort,Literal payload,constant_read ct (sort,payload)) end
          | _ => error "CRT decision is malformed")
          val ((read,definition),updated) = (case shape of
            Decision _ => bind index sort body local_ctxt | Literal _ => ((body,NONE),local_ctxt))
          val node = {id=index,kind=sort,shape=shape,read=read,definition=definition}: node
        in (Inttab.update_new (index,node) rows,updated) end
    in fold_index add declarations (Inttab.empty,ctxt) end

  fun materialize ctxt max_nodes = fst o materialize_in false ctxt max_nodes

  (* Publish one balanced table per typed axis layer, reusing the shared
     selected-list proof when an edge actually needs its reader equation. *)
  fun materialize_definitions lthy max_nodes declarations =
    let
      val ctxt = Local_Theory.target_of lthy
      val parsed = materialize ctxt max_nodes declarations
      val ordered = Inttab.dest parsed
      val literals = map_filter (fn (id,node: node) =>
        (case #shape node of Literal _ => SOME (id,node) | _ => NONE)) ordered
      fun group sort axis (known,theory) =
        let
          val current = Local_Theory.target_of theory
          fun in_group (_,node: node) = #kind node = sort andalso
            (case #shape node of Decision (a,_) => a = axis | _ => false)
          val nodes = filter in_group ordered
          fun branch (_,node: node) =
            (case #shape node of Decision (_,links) =>
              Thm.term_of (build_choice current axis sort
                (map (fn (mask,child) => (mask,child,get known child)) links))
            | _ => error "A named decision layer contains a literal")
          fun name Selector = "selector" | name Control = "control" | name Summary = "summary"
        in if null nodes then (known,theory)
          else
            let
              val (table,updated) = Comma_CRT_Balanced_Table.make
                ("crt_" ^ name sort ^ "_layer_" ^ Int.toString axis) (read_type sort)
                (map branch nodes) theory
              val target = Local_Theory.target_of updated
              val nth = Const (@{const_name nth}, HOLogic.listT (read_type sort) -->
                @{typ nat} --> read_type sort) $ #table table
              fun install (index,(id,node: node)) =
                let
                  val read = Thm.cterm_of target (nth $ nat index)
                  val proof = Lazy.lazy (fn () => #lookup table index)
                in Inttab.update_new (id,{id=id,kind=sort,shape= #shape node,
                  read=read,definition=SOME proof}: node) end
            in (fold_index install nodes known,updated) end
        end
      fun layer axis = fold (fn sort => group sort axis) [Selector,Control,Summary]
    in fold layer (rev (0 upto (length domains - 1))) (Inttab.make literals,lthy) end

  type proposal = {roots: (int * node) list, nodes: node Inttab.table, bindings: value list}

  fun field name table =
    (case Symtab.lookup table name of SOME result => result
      | NONE => error ("Missing CRT proposal field " ^ name))

  fun document_in compact ctxt max_nodes sort tree =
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
      val (nodes,local_ctxt) = materialize_in compact ctxt max_nodes rows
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
    in ({roots=roots,nodes=nodes,bindings=bindings}: proposal,local_ctxt) end

  fun document ctxt max_nodes sort = fst o document_in false ctxt max_nodes sort
end
