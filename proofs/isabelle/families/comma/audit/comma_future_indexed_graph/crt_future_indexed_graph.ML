(* One source-owned payload table supplies each checked graph row. Parsed
   child IDs select requests only; the kernel verifies every resulting edge. *)
structure Comma_Future_Indexed_Graph =
struct
  structure Inputs = Comma_CRT_Indexed_Future_Payloads
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  open Comma_CRT_Proposals

  fun make ctxt (api: Inputs.api) row_limit graph_limit =
    let
      val _ = if row_limit > 0 andalso graph_limit > 0 then ()
        else error "Indexed Future graph needs positive checked-work budgets"
      val rows = #rows api
      val graph = Graph.graph_rows_of $ rows
      val states = @{term "comma_future_class_states :: nat comma_future_class_row list \<Rightarrow> nat set"} $ graph
      val children = @{term "comma_future_class_children :: nat comma_future_class_row list \<Rightarrow>
        nat \<Rightarrow> nat option \<times> nat option"} $ graph
      val live = @{term comma_future_indexed_graph_live} $ #payloads api
      val ordered = @{term "comma_future_ordered_children ::
        (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> nat list"} $ children
      val cache = Unsynchronized.ref (Inttab.empty: Inputs.row_receipt Inttab.table)
      val reads = Unsynchronized.ref 0
      fun get key = (case Inttab.lookup (!cache) key of SOME row => row | NONE =>
        let
          val _ = if !reads < row_limit then reads := !reads + 1
            else error "Indexed Future graph exceeds its row lookup budget"
          val row = #get_row api ctxt key
          val _ = cache := Inttab.update_new (key,row) (!cache)
        in row end)
      fun targets (row: Inputs.row_receipt) = Graph.slots (#children (#row row))
      fun prove extra term = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop term)
        (fn {context,...} => SOLVED' (SELECT_GOAL (auto_tac
          (context |> Simplifier.add_simps extra))) 1)
      fun member key = #label (get key) RS @{thm comma_future_labeled_output_in_graph}
      fun status key =
        let
          val receipt = get key
          val proposition = live $ nat key
          val wanted = if #live (#row receipt) then proposition else HOLogic.mk_not proposition
        in prove [@{thm comma_future_indexed_graph_live_def},#class receipt] wanted end
      fun shape key =
        let
          val receipt = get key
          val successors = targets receipt
          val successor_facts = maps (fn id => [member id,status id]) successors
          val proposition = @{term "comma_future_local_shape :: nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
            (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $
            states $ live $ children $ nat key
          val rules = @{thms comma_future_local_shape_def comma_future_edge_def} @
            [#children receipt,status key] @ successor_facts
        in prove rules proposition end
      val checked_children = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
      fun ordered_row key =
        (case Inttab.lookup (!checked_children) key of SOME fact => fact | NONE =>
          let
            val receipt = get key
            val rhs = HOLogic.mk_list @{typ nat} (map nat (targets receipt))
            val equation = HOLogic.mk_eq (ordered $ nat key,rhs)
            val fact = prove (@{thms comma_future_ordered_children_def comma_future_edge_def} @
              [#children receipt]) equation
            val _ = checked_children := Inttab.update_new (key,fact) (!checked_children)
          in fact end)
      fun dead_row key = {children=ordered_row key,dead=status key}
      val issuer = Comma_Future_Graph_Assembly.make ctxt states live children
        {member=member,shape=shape,status=status,dead_row=dead_row} graph_limit
      fun group_domain keys =
        let
          val _ = if not (null keys) andalso length (distinct (op =) keys) = length keys
            then () else error "Indexed Future group needs distinct admitted class keys"
          val q = Free ("future_class",@{typ nat})
          val key_set = HOLogic.mk_set @{typ nat} (map nat keys)
          val premise = HOLogic.mk_Trueprop (HOLogic.mk_mem (q,key_set))
        in (q,key_set,premise) end
      fun issue_group keys =
        let
          val (q,_,premise) = group_domain keys
          val facts = map (#issue issuer) keys
          val goal = HOLogic.mk_Trueprop (@{term "comma_future_local_receipt ::
            nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
              (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $
            states $ live $ children $ q)
        in Goal.prove ctxt ["future_class"] [premise] goal (fn {context,prems} =>
          let val restricted = put_simpset HOL_basic_ss context |>
            Simplifier.add_simps (@{thms insert_iff empty_iff} @ facts)
          in Method.insert_tac context prems 1 THEN
            SOLVED' (SELECT_GOAL (auto_tac restricted)) 1 end) end
      fun close_group keys =
        let
          val (q,key_set,premise) = group_domain keys
          val set_of = @{term "set :: nat list \<Rightarrow> nat set"}
          val included = @{term "(\<subseteq>) :: nat set \<Rightarrow> nat set \<Rightarrow> bool"}
          val target = HOLogic.mk_Trueprop (included $ (set_of $ (ordered $ q)) $ key_set)
          val rows = map ordered_row keys
          val checked = Goal.prove ctxt ["future_class"] [premise] target
            (fn {context,prems,...} =>
              Method.insert_tac context prems 1 THEN
              SOLVED' (SELECT_GOAL (auto_tac (context |> Simplifier.add_simps rows))) 1)
        in @{thm comma_future_group_edges_closed} OF [checked] end
    in {states=states,live=live,children=children,issue= #issue issuer,
      issue_group=issue_group,close_group=close_group,issued= #issued issuer,dead_issued= #dead_issued issuer,
      reads=fn () => !reads,keys=fn () => Inttab.keys (!cache),
      row=get,targets=fn key => targets (get key)} end
end
