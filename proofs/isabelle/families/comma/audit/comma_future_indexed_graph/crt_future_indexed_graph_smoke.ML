(* Exercise four checked source-proposal class roots over the full single
   indexed graph. Adjacent groups of canonical keys share the selected
   payload table and are recombined by kernel receipt composition. *)
structure Comma_Future_Indexed_Graph_Smoke =
struct
  open Comma_CRT_Proposals
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val api = Comma_CRT_Indexed_Future_Payloads.require (Proof_Context.theory_of ctxt)
      val scope = Comma_Future_Indexed_Graph.make ctxt api 32 32
      fun class_receipt_term key = @{term "comma_future_local_receipt ::
        nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
          (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $
        (#states scope) $ (#live scope) $ (#children scope) $ nat key
      fun specialize_interval_receipt ticket key =
        let
          fun discharge (premise,index) =
            let
              val member = Goal.prove ctxt [] [] premise
                (fn {context,...} =>
                  resolve_tac context [@{thm atLeastLessThan_iff[THEN iffD2]}] 1 THEN
                  resolve_tac context [@{thm conjI}] 1 THEN
                  ALLGOALS (Arith_Data.arith_tac context))
            in resolve_tac ctxt [member] index end
          val expected = HOLogic.mk_Trueprop (class_receipt_term key)
        in Goal.prove ctxt [] [] expected
          (fn {context,...} => resolve_tac context [#interval_receipt scope ticket] 1 THEN
            SUBGOAL discharge 1) end
      val _ = map (#issue scope) [7,8,39,1727]
      val keys = #keys scope ()
      val _ = if length keys = 11 andalso keys = sort int_ord keys then ()
        else error "Unexpected or noncanonical dead component extent"
      val expanded = #row (#row scope 1727)
      val _ = if #key expanded = 1727 andalso #height expanded = 1 andalso
          #terminal expanded = 6 andalso not (#live expanded) andalso
          Comma_CRT_Indexed_Future_Payloads.Graph.slots (#children expanded) = [3645,6053]
        then () else error "Indexed graph expansion changed the checked class 1727 row"
      val split = length keys div 2
      val left_keys = take split keys
      val right_keys = drop split keys
      val _ = if left_keys @ right_keys = keys andalso
          length (distinct (op =) left_keys) = length left_keys andalso
          length (distinct (op =) right_keys) = length right_keys andalso
          List.all (fn key => not (member (op =) right_keys key)) left_keys
        then () else error "Indexed Future key groups are not an adjacent partition"
      val left_receipts = #issue_group scope left_keys
      val right_receipts = #issue_group scope right_keys
      val states_exact = Drule.infer_instantiate ctxt
        [(("payloads",0),Thm.cterm_of ctxt (#payloads api))]
        @{thm comma_future_indexed_graph_states}
      val state_lhs = fst (HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of states_exact)))
      val _ = if Envir.beta_eta_contract state_lhs aconv
          Envir.beta_eta_contract (#states scope) then ()
        else error "Indexed graph state theorem names another payload table"
      val nat_setT = HOLogic.mk_setT @{typ nat}
      fun key_set ids = HOLogic.mk_set @{typ nat} (map nat ids)
      val scope_set = key_set keys
      val left_set = key_set left_keys
      val right_set = key_set right_keys
      val set_union = Const (@{const_name sup},nat_setT --> nat_setT --> nat_setT)
      val union_set = set_union $ left_set $ right_set
      val subset = @{term "(\<subseteq>) :: nat set \<Rightarrow> nat set \<Rightarrow> bool"}
      val group_partition = Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_eq (scope_set,union_set)))
        (fn {context,...} => SOLVED' (SELECT_GOAL (auto_tac context)) 1)
      val group_coverage = Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop (subset $ scope_set $ union_set))
        (fn {context,...} => Method.insert_tac context [group_partition] 1 THEN
          SOLVED' (SELECT_GOAL (auto_tac context)) 1)
      fun member_fact key =
        #label (#row scope key) RS @{thm comma_future_labeled_output_in_graph}
      fun group_bound ids group =
        let
          val receipts = map member_fact ids
          val proposition = HOLogic.mk_Trueprop (subset $ group $ #states scope)
        in Goal.prove ctxt [] [] proposition
          (fn {context,...} => Method.insert_tac context receipts 1 THEN
            SOLVED' (SELECT_GOAL (auto_tac context)) 1)
        end
      val left_bound = group_bound left_keys left_set
      val right_bound = group_bound right_keys right_set
      val covered_bound = @{thm comma_future_indexed_group_scope_bound} OF
        [states_exact,left_bound,right_bound,group_coverage]
      val complete = @{thm comma_future_indexed_group_receipts_merge} OF
        [group_coverage,left_receipts,right_receipts]
      val zero_class_interval = #issue_interval scope 0 1
      val zero_interval_receipt = #interval_receipt scope zero_class_interval
      val zero_payload_bound = #interval_upper_bound scope zero_class_interval
      val zero_interval_bound =
        @{thm comma_future_indexed_interval_payload_bound} OF [zero_payload_bound]
      val zero_state_bound = @{thm comma_future_indexed_interval_state_bound} OF
        [states_exact,zero_interval_bound]
      val zero_class_receipt = specialize_interval_receipt zero_class_interval 0
      val zero_class_bounds = #interval_bounds scope zero_class_interval
      val zero_row = #row scope 0
      val _ = if zero_class_bounds = (0,1) andalso #key (#row zero_row) = 0 andalso
          #height (#row zero_row) = 0 andalso
          #terminal (#row zero_row) = 0 andalso not (#live (#row zero_row)) andalso
          Graph.slots (#children (#row zero_row)) = [] then ()
        else error "Zero-based indexed interval lost its checked terminal row"
      val seven_class_interval = #issue_interval scope 7 8
      val eight_class_interval = #issue_interval scope 8 9
      val indexed_pair = #merge_intervals scope seven_class_interval eight_class_interval
      val pair_receipt = #interval_receipt scope indexed_pair
      val pair_payload_bound = #interval_upper_bound scope indexed_pair
      val pair_interval_bound =
        @{thm comma_future_indexed_interval_payload_bound} OF [pair_payload_bound]
      val pair_state_bound = @{thm comma_future_indexed_interval_state_bound} OF
        [states_exact,pair_interval_bound]
      val ordered_pair_class_receipt = specialize_interval_receipt indexed_pair 8
      val pair_bounds = #interval_bounds scope indexed_pair
      val eight = #row scope 8
      val _ = if pair_bounds = (7,9) andalso #key (#row eight) = 8 andalso
          #height (#row eight) = 0 andalso #terminal (#row eight) = 5 andalso
          not (#live (#row eight)) andalso
          Graph.slots (#children (#row eight)) = [0,3645] then ()
        else error "Adjacent indexed interval changed its ordered fork row"
      val row_reads_before_repeat = #reads scope ()
      val zero_class_again = #issue_interval scope 0 1
      val _ = if zero_class_again = zero_class_interval andalso
          #reads scope () = row_reads_before_repeat then ()
        else error "Indexed Future interval cache repeated source-row work"
      val _ = if #keys scope () = keys then () else error "Dead component omitted a successor"
      val _ = if List.all (fn key => List.all (fn child => member (op =) keys child)
          (#targets scope key)) keys then () else error "Dead component is not closed"
      val _ = if #issued scope () = 11 andalso #dead_issued scope () = 11 then ()
        else error "Indexed Future graph did not share dead receipts"
      val closed = #close_group scope keys
      val accepted_reads = #reads scope ()
      val accepted_issued = #issued scope ()
      val accepted_dead = #dead_issued scope ()
      fun rejects label action = (case Exn.capture action () of Exn.Exn (ERROR _) => ()
        | Exn.Exn exn => Exn.reraise exn | _ => error ("Indexed graph accepted " ^ label))
      val _ = rejects "a foreign class" (fn () => #issue scope (#count api))
      val _ = rejects "an empty class group" (fn () => #issue_group scope [])
      val _ = rejects "a duplicate class group" (fn () => #issue_group scope [7,7])
      val _ = rejects "a group missing its ordered successors" (fn () => #close_group scope [7])
      val _ = rejects "an empty interval" (fn () => #issue_interval scope 4 4)
      val _ = rejects "an interval beyond the exact payload length"
        (fn () => #issue_interval scope (#count api) (#count api + 1))
      val _ = rejects "interval composition with a gap"
        (fn () => #merge_intervals scope zero_class_interval seven_class_interval)
      val _ = rejects "overlapping interval composition"
        (fn () => #merge_intervals scope indexed_pair eight_class_interval)
      val direct_scope = Comma_Future_Indexed_Graph.make ctxt api 32 32
      val direct_pair = #issue_interval direct_scope 7 9
      val direct_receipt = #interval_receipt direct_scope direct_pair
      val _ = if #interval_bounds direct_scope direct_pair = (7,9) andalso
          Thm.prop_of direct_receipt aconv Thm.prop_of pair_receipt andalso
          #issue_interval direct_scope 7 9 = direct_pair then ()
        else error "Direct indexed interval changed its checked receipt or identity"
      val _ = rejects "an interval ticket from another owner"
        (fn () => #interval_receipt scope direct_pair)
      val tiny_scope = Comma_Future_Indexed_Graph.make ctxt api 1 32
      val _ = rejects "an interval exceeding its row-work allowance"
        (fn () => #issue_interval tiny_scope 7 9)
      val _ = if #reads tiny_scope () = 0 then ()
        else error "Refused interval consumed row work"
      val seven = #row scope 7
      val changed = HOLogic.mk_prod (Graph.nat_option (SOME 2427),Graph.nat_option (SOME 0))
      val bad = HOLogic.mk_Trueprop (HOLogic.mk_eq (#children scope $ nat 7,changed))
      val _ = rejects "swapped ordered slots" (fn () => Goal.prove ctxt [] [] bad
        (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps [#children seven])) 1))
      val _ = writeln ("Indexed Future dead component roots=7,8,39,1727 classes=" ^ Int.toString (length keys) ^
        " adjacent_groups=" ^ Int.toString (length left_keys) ^ "+" ^ Int.toString (length right_keys) ^
        " bounded_intervals=[0,1),[7,9)" ^
        " issued=" ^ Int.toString accepted_issued ^ " dead=" ^ Int.toString accepted_dead ^
        " row_lookups=" ^ Int.toString accepted_reads ^
        " refused_row_lookups=" ^ Int.toString (#reads scope () - accepted_reads))
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "indexed Future adjacent class-group coverage"
        [#size api,states_exact,left_receipts,right_receipts,left_bound,right_bound,
          group_partition,group_coverage,covered_bound,complete,closed,zero_interval_receipt,
          zero_payload_bound,zero_interval_bound,zero_state_bound,zero_class_receipt,pair_receipt,
          ordered_pair_class_receipt,pair_payload_bound,pair_interval_bound,pair_state_bound,
          direct_receipt]
      val checked = [#size api,states_exact,left_receipts,right_receipts,left_bound,right_bound,
        group_partition,group_coverage,covered_bound,complete,closed,zero_interval_receipt,
        zero_payload_bound,zero_interval_bound,zero_state_bound,zero_class_receipt,pair_receipt,
        ordered_pair_class_receipt,
        pair_payload_bound,pair_interval_bound,pair_state_bound,direct_receipt]
      val _ = if null (Thm_Deps.all_oracles checked) andalso
          not (Thm_Deps.has_skip_proof checked) then ()
        else error "Indexed Future class-group coverage has an oracle or skip"
    in #2 (Local_Theory.note ((Binding.name "comma_future_indexed_dead_component",[]),
      checked) lthy) end
end
