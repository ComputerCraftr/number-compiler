(* Validate the complete ordered class graph from the already-decoded source
   proposal. Numeric keys are only table references. Dead order is derived as
   a transient topological witness and is never stored on a class row. *)
structure Comma_CRT_Future_Class_Graph_Verifier =
struct
  open Comma_CRT_Proposals

  datatype children = No_Children | Ordered_Children of int * int
  type row = {key: int, height: int, terminal: int, live: bool, children: children}
  type certificate = {labeled_rows: term, theorem: thm}

  val graph_rows_of = @{term "comma_future_labeled_graph_rows ::
    nat comma_future_labeled_class_row list \<Rightarrow> nat comma_future_class_row list"}
  val output_at = @{term "comma_future_labeled_output_lookup ::
    nat comma_future_labeled_class_row list \<Rightarrow> nat \<Rightarrow> (nat \<times> comma_decade_terminal) option"}
  val class_at = @{term "comma_future_class_lookup ::
    nat comma_future_class_row list \<Rightarrow> nat \<Rightarrow> (bool \<times> (nat option \<times> nat option)) option"}
  val rows_checked = @{term "comma_future_class_rows_checked ::
    nat comma_future_class_row list \<Rightarrow> nat list \<Rightarrow> bool"}

  fun nat_option NONE = Const (@{const_name None}, @{typ "nat option"})
    | nat_option (SOME value) =
        Const (@{const_name Some}, @{typ nat} --> @{typ "nat option"}) $ nat value

  fun parse_children (Items [Items [String "none"]]) = No_Children
    | parse_children (Items [Items [String "N",Number north],Items [String "Z",Number zero]]) =
        Ordered_Children (north,zero)
    | parse_children _ = error "Future class has malformed or reordered child slots"

  fun parse_row key declaration =
    (case declaration of
      Items [Number height,Number terminal_code,Number live_code,children_data] =>
        let
          val _ = if height >= 0 then () else error "Future class has negative height"
          val _ = ignore (terminal terminal_code)
          val live = (case live_code of 0 => false | 1 => true
            | _ => error "Future class Live field is not Boolean")
          val children = parse_children children_data
          val _ = (case (terminal_code,children) of
              (0,No_Children) => ()
            | (0,Ordered_Children _) => error "Terminal future class has child slots"
            | (_,No_Children) => error "Fork future class is missing ordered child slots"
            | _ => ())
        in {key=key,height=height,terminal=terminal_code,live=live,children=children}: row end
    | _ => error "Future class row has the wrong field layout")

  fun slots (No_Children) = []
    | slots (Ordered_Children (north,zero)) = [north,zero]

  fun lookup_row (rows: row Vector.vector) key =
    if key < 0 orelse key >= Vector.length rows then
      error "Future class child is outside the admitted graph"
    else Vector.sub (rows,key)

  fun typed_rows declarations =
    if null declarations orelse length declarations > 10000 then
      error "Future class graph is empty or exceeds its input bound"
    else
      let
        val decoded = map_index (fn (key,declaration) => parse_row key declaration) declarations
        val indexed = Vector.fromList decoded
        val _ = Vector.appi (fn (index,row: row) =>
          if #key row = index then () else error "Future class row key differs from its array index")
          indexed
        val _ = List.app (fn (row: row) => List.app (fn child => ignore (lookup_row indexed child))
          (slots (#children row))) decoded
        fun live_children (row: row) =
          length (filter (fn child => #live (lookup_row indexed child)) (slots (#children row)))
        val _ = List.app (fn (row: row) =>
          if (if #live row then live_children row = 1 else live_children row = 0)
          then () else error ("Future class has inconsistent Live slots at key " ^ Int.toString (#key row))) decoded
        val edge_count = fold (fn (row: row) => fn count => count + length (slots (#children row)))
          decoded 0
        val live_count = length (filter #live decoded)
      in (decoded,indexed,{edges=edge_count,live=live_count}: {edges: int,live: int}) end

  fun dead_elimination (rows: row Vector.vector) =
    let
      val n = Vector.length rows
      val dead = Array.array (n,false)
      val removed = Array.array (n,false)
      val pending = Array.array (n,0)
      val parents = Array.array (n,[]: int list)
      val dead_count = Unsynchronized.ref 0
      fun row_dead_children (row: row) =
        filter (fn child => not (#live (lookup_row rows child))) (slots (#children row))
      val _ = Vector.appi (fn (index,row: row) =>
        if #key row <> index then error "Future dead graph key differs from array index"
        else if #live row then ()
        else
          let
            val _ = dead_count := !dead_count + 1
            val children = row_dead_children row
            val _ = Array.update (dead,index,true)
            val _ = Array.update (pending,index,length children)
            val _ = List.app (fn child =>
              Array.update (parents,child,index :: Array.sub (parents,child))) children
          in () end) rows
      val initial_queue = List.tabulate (n, I)
        |> filter (fn key => Array.sub (dead,key) andalso Array.sub (pending,key) = 0)

      fun decrement parent queue =
        let
          val count = Array.sub (pending,parent)
          val _ = if count <= 0 then error "Future dead-order indegree underflow" else ()
          val next = count-1
          val _ = Array.update (pending,parent,next)
        in if next = 0 then parent::queue else queue end

      fun loop [] removed_count order =
            if removed_count = !dead_count then rev order
            else error "Future class graph contains a dead cycle"
        | loop (key::queue) removed_count order =
            if Array.sub (removed,key) then loop queue removed_count order
            else
              let
                val _ = Array.update (removed,key,true)
                val queue' = fold decrement (Array.sub (parents,key)) queue
              in loop queue' (removed_count+1) (key::order) end

      val order = loop initial_queue 0 []
    in {order=order,rows=n,dead= !dead_count}: {order: int list,rows: int,dead: int} end

  fun record_terms (rows: row list) =
    let
      val constructor = @{term "\<lambda>(key::nat) (live::bool) (slots::nat option \<times> nat option).
        \<lparr>comma_future_class_key = key, comma_future_class_live = live,
          comma_future_class_slots = slots\<rparr>"}
      val row_type = @{typ "nat comma_future_class_row"}
      val terminal_type = @{typ comma_decade_terminal}
      val label_type = HOLogic.mk_prodT (@{typ nat},terminal_type)
      val labeled_type = HOLogic.mk_prodT (row_type,label_type)
      fun make (row: row) =
        let
          val child_terms = (case #children row of
              No_Children => HOLogic.mk_prod (nat_option NONE,nat_option NONE)
            | Ordered_Children (north,zero) =>
                HOLogic.mk_prod (nat_option (SOME north),nat_option (SOME zero)))
          val live_term = if #live row then @{term True} else @{term False}
          val class_row = Envir.beta_norm (list_comb (constructor,[nat (#key row),live_term,child_terms]))
          val label = HOLogic.mk_prod (nat (#height row),terminal (#terminal row))
        in HOLogic.mk_prod (class_row,label) end
      val labeled_rows = HOLogic.mk_list labeled_type (map make rows)
    in labeled_rows end

  fun require_rejected label action =
    (case Exn.capture action () of
      Exn.Exn (ERROR _) => ()
    | _ => error ("Future class verifier accepted " ^ label))

  fun check_negative_controls () =
    let
      fun fork live north zero = Items [Number 0,Number 2,Number live,
        Items [Items [String "N",Number north],Items [String "Z",Number zero]]]
      fun terminal live = Items [Number 0,Number 0,Number live,Items [Items [String "none"]]]
      val _ = require_rejected "a foreign child reference"
        (fn () => typed_rows [fork 0 0 7])
      val _ = require_rejected "a dead self-cycle"
        (fn () => let val (_,rows,_) = typed_rows [fork 0 0 0]
          in dead_elimination rows end)
      val _ = require_rejected "two live child slots"
        (fn () => typed_rows [fork 1 1 1, fork 1 1 1, terminal 0])
    in () end

  fun demand_facts ctxt ({labeled_rows,...}: certificate)
      (key,height,terminal_code,live,children) =
    let
      val output_lookup = output_at $
        labeled_rows $ nat key
      val output_value = HOLogic.mk_prod (nat height,terminal terminal_code)
      val label_type = HOLogic.mk_prodT (@{typ nat},@{typ comma_decade_terminal})
      val output_some = Const (@{const_name Some},label_type -->
        Type (@{type_name option},[label_type])) $ output_value
      val output_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (output_lookup,output_some))
      val output = Goal.prove ctxt [] [] output_goal
        (fn {context,...} =>
          let val ss = context |> Simplifier.add_simps
            ([ @{thm comma_future_labeled_output_lookup_def}] @ @{thms map_of_Cons_code})
          in simp_tac ss 1 end)

      val graph_rows = graph_rows_of $ labeled_rows
      val slot_value = (case children of
          No_Children => HOLogic.mk_prod (nat_option NONE,nat_option NONE)
        | Ordered_Children (north,zero) =>
            HOLogic.mk_prod (nat_option (SOME north),nat_option (SOME zero)))
      val live_value = if live then @{term True} else @{term False}
      val row_type = HOLogic.mk_prodT (@{typ bool},fastype_of slot_value)
      val row_value = HOLogic.mk_prod (live_value,slot_value)
      val row_some = Const (@{const_name Some},row_type --> Type (@{type_name option},[row_type])) $
        row_value
      val row_lookup = class_at $ graph_rows $ nat key
      val row_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (row_lookup,row_some))
      val row_binding = Goal.prove ctxt [] [] row_goal
        (fn {context,...} =>
          let val ss = context |> Simplifier.add_simps
            ([ @{thm comma_future_labeled_graph_rows_def},
               @{thm comma_future_class_lookup_def}] @ @{thms map_of_Cons_code})
          in simp_tac ss 1 end)
    in (output,row_binding) end

  fun certify ctxt declarations =
    let
      val _ = check_negative_controls ()
      val (rows,indexed,shape_stats) = typed_rows declarations
      val elimination = dead_elimination indexed
      val dead = #order elimination
      (* Preserve the one-to-one key/index layout in the kernel-facing table;
         the topological witness remains a separate proof-only list. *)
      val labeled_rows = record_terms rows
      val _ = writeln ("Future class graph rows=" ^ Int.toString (#rows elimination) ^
        " edges=" ^ Int.toString (#edges shape_stats) ^
        " live=" ^ Int.toString (#live shape_stats) ^
        " dead_eliminated=" ^ Int.toString (#dead elimination))
      val dead_term = HOLogic.mk_list @{typ nat} (map nat dead)
      val graph_rows = graph_rows_of $ labeled_rows
      val predicate = rows_checked $ graph_rows $ dead_term
      val theorem = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop predicate)
        (fn {context,...} =>
          let val ss = context |> Simplifier.add_simps
            (@{thms comma_future_class_check_simps} @
              @{thms comma_future_labeled_graph_rows_def insert_Diff_if})
          in simp_tac ss 1 end)
    in {labeled_rows=labeled_rows,theorem=theorem}: certificate end

end
