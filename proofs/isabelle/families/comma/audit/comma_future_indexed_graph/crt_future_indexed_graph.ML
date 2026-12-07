(* One source-owned payload table supplies each checked graph row. Parsed
   child IDs select requests only; the kernel verifies every resulting edge. *)
structure Comma_Future_Indexed_Graph =
struct
  structure Inputs = Comma_CRT_Indexed_Future_Payloads
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  open Comma_CRT_Proposals

  type interval_handle = unit Unsynchronized.ref
  type interval_entry =
    {ticket: interval_handle, lower: int, upper: int,
     receipt: thm, upper_bound: thm}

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
      val property = @{term "comma_future_local_receipt ::
        nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
          (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $
        states $ live $ children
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
          val goal = HOLogic.mk_Trueprop (property $ q)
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
      val interval_entries = Unsynchronized.ref ([]: interval_entry list)
      fun interval_by_bounds lower upper =
        List.find (fn (entry: interval_entry) =>
          #lower entry = lower andalso #upper entry = upper) (!interval_entries)
      fun interval_by_handle ticket =
        (case List.find (fn (entry: interval_entry) => #ticket entry = ticket)
            (!interval_entries) of
          SOME entry => entry
        | NONE => error "Indexed Future interval handle is foreign or stale")
      fun nat_le left right =
        Goal.prove ctxt [] []
          (HOLogic.mk_Trueprop (HOLogic.mk_binrel @{const_name less_eq}
            (nat left,nat right)))
          (fn {context,...} => Arith_Data.arith_tac context 1)
      fun issue_interval lower upper =
        if lower < 0 orelse upper <= lower then
          error "Indexed Future interval must be nonempty and ordered"
        else if upper > #count api then
          error "Indexed Future interval exceeds the exact payload table length"
        else if upper - lower > row_limit then
          error "Indexed Future interval exceeds its bounded row-work allowance"
        else
          (case interval_by_bounds lower upper of
            SOME entry => #ticket entry
          | NONE =>
              let
                fun report stage = Comma_Proof_Profile.report
                  ("indexed interval " ^ Int.toString lower ^ ".." ^
                    Int.toString upper ^ " stage=" ^ stage)
                val keys = List.tabulate (upper - lower,fn offset => lower + offset)
                val _ = report "group"
                val group_receipt = issue_group keys
                val _ = report "range"
                val nat_setT = HOLogic.mk_setT @{typ nat}
                val nat_listT = HOLogic.listT @{typ nat}
                val upt = Const (@{const_name upt},@{typ nat} --> @{typ nat} --> nat_listT)
                val set = Const (@{const_name set},nat_listT --> nat_setT)
                val interval = Const (@{const_name atLeastLessThan},
                  @{typ nat} --> @{typ nat} --> nat_setT) $ nat lower $ nat upper
                val range_list = upt $ nat lower $ nat upper
                val keys_list = HOLogic.mk_list @{typ nat} (map nat keys)
                val key_set = HOLogic.mk_set @{typ nat} (map nat keys)
                val range_enumeration = Goal.prove ctxt [] []
                  (HOLogic.mk_Trueprop (HOLogic.mk_eq (range_list,keys_list)))
                  (fn {context,...} => asm_full_simp_tac
                    (context |> Simplifier.add_simps @{thms upt_rec}) 1)
                val range_to_set = Goal.prove ctxt [] []
                  (HOLogic.mk_Trueprop (HOLogic.mk_eq (interval,set $ range_list)))
                  (fn {context,...} => resolve_tac context [@{thm set_upt[symmetric]}] 1)
                val set_to_keys = Goal.prove ctxt [] []
                  (HOLogic.mk_Trueprop (HOLogic.mk_eq (set $ range_list,key_set)))
                  (fn {context,...} => Method.insert_tac context [range_enumeration] 1 THEN
                    SOLVED' (asm_full_simp_tac context) 1)
                val interval_to_keys = @{thm trans} OF [range_to_set,set_to_keys]
                val _ = report "transport"
                val q = Free ("interval_class",@{typ nat})
                val in_range = HOLogic.mk_Trueprop (HOLogic.mk_mem (q,interval))
                val receipt = Goal.prove ctxt ["interval_class"] [in_range]
                  (HOLogic.mk_Trueprop (property $ q))
                  (fn {context,prems,...} =>
                    let
                      val exact_membership = Simplifier.rewrite_rule
                        (put_simpset HOL_basic_ss context)
                        [mk_meta_eq interval_to_keys] (hd prems)
                    in resolve_tac context [group_receipt OF [exact_membership]] 1 end)
                val _ = report "bound"
                val payload_length = Const (@{const_name size},
                  fastype_of (#payloads api) --> @{typ nat}) $ #payloads api
                val upper_bound = Goal.prove ctxt [] []
                  (HOLogic.mk_Trueprop (HOLogic.mk_binrel @{const_name less_eq}
                    (nat upper,payload_length)))
                  (fn {context,...} => Method.insert_tac context [#size api] 1 THEN
                    asm_full_simp_tac
                      (context |> Simplifier.add_simps [#size api]) 1)
                val _ = @{thm comma_future_indexed_interval_payload_bound} OF [upper_bound]
                val ticket = Unsynchronized.ref ()
                val entry: interval_entry =
                  {ticket=ticket,lower=lower,upper=upper,
                   receipt=receipt,upper_bound=upper_bound}
                val _ = interval_entries := entry :: !interval_entries
              in ticket end)
      fun merge_intervals left_ticket right_ticket =
        let
          val left = interval_by_handle left_ticket
          val right = interval_by_handle right_ticket
          val lower = #lower left
          val middle = #upper left
          val upper = #upper right
          val _ = if middle = #lower right then () else
            error "Indexed Future intervals overlap or leave a gap"
        in
          (case interval_by_bounds lower upper of
            SOME entry => #ticket entry
          | NONE =>
              let
                val left_endpoint = nat_le lower middle
                val right_endpoint = nat_le middle upper
                val rule = Drule.infer_instantiate ctxt
                  (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value))
                    [("receipt",property),("lower",nat lower),
                      ("middle",nat middle),("upper",nat upper)])
                  @{thm comma_future_indexed_interval_receipts_merge}
                val q = Free ("interval_class",@{typ nat})
                val range = @{term "atLeastLessThan :: nat \<Rightarrow> nat \<Rightarrow> nat set"} $
                  nat lower $ nat upper
                val source = HOLogic.mk_Trueprop (HOLogic.mk_mem (q,range))
                val receipt = Goal.prove ctxt ["interval_class"] [source]
                  (HOLogic.mk_Trueprop (property $ q))
                  (fn {context,prems,...} =>
                    resolve_tac context [rule] 1 THEN
                    resolve_tac context [left_endpoint] 1 THEN
                    resolve_tac context [right_endpoint] 1 THEN
                    resolve_tac context [#receipt left] 1 THEN assume_tac context 1 THEN
                    resolve_tac context [#receipt right] 1 THEN assume_tac context 1 THEN
                    resolve_tac context prems 1)
                val ticket = Unsynchronized.ref ()
                val entry: interval_entry =
                  {ticket=ticket,lower=lower,upper=upper,
                   receipt=receipt,upper_bound= #upper_bound right}
                val _ = interval_entries := entry :: !interval_entries
              in ticket end)
        end
      fun interval_receipt ticket = #receipt (interval_by_handle ticket)
      fun interval_upper_bound ticket = #upper_bound (interval_by_handle ticket)
      fun interval_bounds ticket =
        let val entry = interval_by_handle ticket
        in (#lower entry,#upper entry) end
    in {states=states,live=live,children=children,issue= #issue issuer,
      issue_group=issue_group,close_group=close_group,issued= #issued issuer,dead_issued= #dead_issued issuer,
      reads=fn () => !reads,keys=fn () => Inttab.keys (!cache),
      row=get,targets=fn key => targets (get key),
      issue_interval=issue_interval,merge_intervals=merge_intervals,
      interval_receipt=interval_receipt,interval_upper_bound=interval_upper_bound,
      interval_bounds=interval_bounds} end
end
