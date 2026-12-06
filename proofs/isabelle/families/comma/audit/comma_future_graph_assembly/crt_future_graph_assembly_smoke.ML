(* The scope is the actual checked source-derived table published by the
   existing dead-class smoke; no second proposal or row table is constructed. *)
structure Comma_Future_Graph_Assembly_Smoke =
struct
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  fun check ctxt =
    let
      open Comma_CRT_Proposals
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require (Proof_Context.theory_of ctxt)
      val fields = (case proposal of Object value => value
        | _ => error "Future graph fixture requires a typed proposal")
      val declarations = (case field "classes" fields of Items rows => Vector.fromList rows
        | _ => error "Future graph fixture requires class declarations")
      val keys = [0,7,2427,8,3645,39,798,4355,5718,1727,6053]
      fun proposal_row key =
        if 0 <= key andalso key < Vector.length declarations then
          Graph.parse_row key (Vector.sub (declarations,key))
        else error "Future graph fixture has a foreign class"
      val table = @{term crt_dead_smoke_rows}
      val rowT = @{typ "nat comma_future_labeled_class_row"}
      val nth = Const (@{const_name nth},fastype_of table --> @{typ nat} --> rowT) $ table
      val selected = HOLogic.mk_list rowT (map (fn i => nth $ nat i) (0 upto 10))
      val graph = Graph.graph_rows_of $ selected
      val states = @{term "comma_future_class_states :: nat comma_future_class_row list \<Rightarrow> nat set"} $ graph
      val children = @{term "comma_future_class_children :: nat comma_future_class_row list \<Rightarrow>
        nat \<Rightarrow> nat option \<times> nat option"} $ graph
      val live = @{term "\<lambda>(rows :: nat comma_future_class_row list) (q :: nat).
        case comma_future_class_lookup rows q of None \<Rightarrow> True | Some (flag,slots) \<Rightarrow> flag"} $ graph
        |> Envir.beta_norm
      val ordered = @{term "comma_future_ordered_children ::
        (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> nat list"} $ children
      val rules = @{thms crt_dead_smoke_rows_def crt_dead_smoke_rows_chunks_def
        comma_future_labeled_graph_rows_def comma_future_class_states_def
        comma_future_class_children_def comma_future_class_lookup_def comma_future_edge_def
        comma_future_ordered_children_def comma_future_local_shape_def}
      fun prove term = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop term)
        (fn {context,...} => SOLVED' (SELECT_GOAL (auto_tac (context |> Simplifier.add_simps rules))) 1)
      fun member key = prove (HOLogic.mk_mem (nat key,states))
      fun shape key = prove (@{term "comma_future_local_shape :: nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
        (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $
        states $ live $ children $ nat key)
      fun status key = prove (HOLogic.mk_not (live $ nat key))
      fun dead_row key =
        let
          val row = proposal_row key
          val targets = (case #children row of Graph.No_Children => []
            | Graph.Ordered_Children (north,zero) => [north,zero])
          val _ = if List.exists (fn value => value = key) keys then () else error "Future graph fixture has a foreign class"
        in {children=prove (HOLogic.mk_eq (ordered $ nat key,
          HOLogic.mk_list @{typ nat} (map nat targets))),dead=status key} end
      val issuer = Comma_Future_Graph_Assembly.make ctxt states live children
        {member=member,shape=shape,status=status,dead_row=dead_row} 12
      val facts = map (#issue issuer) keys
      val first = #issue issuer 0
      val _ = if #issued issuer () = 11 andalso #dead_issued issuer () = 11 then ()
        else error "Actual source graph did not reuse its child receipts"
      val q = Free ("future_class",@{typ nat})
      val receipt = @{term "comma_future_local_receipt :: nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
        (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $
        states $ live $ children $ q
      val key_set = HOLogic.mk_set @{typ nat} (map nat keys)
      val exact_states = prove (HOLogic.mk_eq (states,key_set))
      val inside = HOLogic.mk_Trueprop (HOLogic.mk_mem (q,states))
      val complete = Goal.prove ctxt ["future_class"] [inside] (HOLogic.mk_Trueprop receipt)
        (fn {context,prems} =>
          let
            val member_context = put_simpset HOL_basic_ss context |> Simplifier.add_simps [exact_states]
            val in_keys = Simplifier.simplify member_context (the_single prems)
            val local_context = put_simpset HOL_basic_ss context |>
              Simplifier.add_simps (@{thms insert_iff empty_iff} @ facts)
          in Method.insert_tac context [in_keys] 1 THEN
            SOLVED' (SELECT_GOAL (auto_tac local_context)) 1 end)
      fun rejects name thunk = (case Exn.capture thunk () of Exn.Exn (ERROR _) => ()
        | Exn.Exn exn => Exn.reraise exn | _ => error ("Actual graph accepted " ^ name))
      val _ = rejects "a foreign class" (fn () => #issue issuer 9999)
      val _ = rejects "a changed ordered slot" (fn () => prove (HOLogic.mk_eq
        (ordered $ nat 0,HOLogic.mk_list @{typ nat} [nat 7])))
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "actual source Future graph" (complete::facts)
    in [complete,first] end
end
