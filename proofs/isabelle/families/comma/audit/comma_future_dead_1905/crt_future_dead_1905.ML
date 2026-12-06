(* Discover only the successors demanded by this bounded source proposal. *)
structure Comma_Future_Dead_1905 =
struct
  open Comma_CRT_Proposals
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require (Proof_Context.theory_of ctxt)
      val fields = (case proposal of Object value => value | _ => error "Dead 1905 needs proposal object")
      val declarations = (case field "classes" fields of Items rows => rows
        | _ => error "Dead 1905 needs proposal classes")
      val bound = length declarations
      val pending = Unsynchronized.ref [1905]
      val selected = Unsynchronized.ref (Inttab.empty: Graph.row Inttab.table)
      fun acquire key =
        if Inttab.defined (!selected) key then ()
        else if key < 0 orelse key >= bound then error "Dead 1905 child outside proposal"
        else if Inttab.size (!selected) >= 37 then error "Dead 1905 scope exceeds budget"
        else
          let
            val row = Graph.parse_row key (nth declarations key)
            val _ = if #live row then error "Dead 1905 encountered live class" else ()
            val _ = selected := Inttab.update_new (key,row) (!selected)
            val _ = pending := Graph.slots (#children row) @ !pending
          in () end
      val _ = while not (null (!pending)) do
        (case !pending of [] => () | key::rest => (pending := rest; acquire key))
      val rows = map #2 (Inttab.dest (!selected))
      val _ = if length rows = 37 then () else error "Dead 1905 scope changed"
      val terms = HOLogic.dest_list (Graph.record_terms rows)
      val row_type = fastype_of (hd terms)
      val (table,updated) = Comma_CRT_Balanced_Table.make "crt_dead_1905_rows" row_type terms lthy
      val context = Local_Theory.target_of updated
      val table_term = #table table
      val nat = Comma_CRT_Proposals.nat
      val nth_row = Const (@{const_name nth},fastype_of table_term --> @{typ nat} --> row_type) $ table_term
      val indices = 0 upto (length rows - 1)
      val selected_rows = HOLogic.mk_list row_type (map (fn n => nth_row $ nat n) indices)
      val graph_rows = Graph.graph_rows_of $ selected_rows
      val children = @{term "comma_future_ordered_children ::
        (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> nat list"} $
        (@{term "comma_future_class_children :: nat comma_future_class_row list \<Rightarrow>
          nat \<Rightarrow> nat option \<times> nat option"} $ graph_rows)
      val live = @{term "\<lambda>(rows :: nat comma_future_class_row list) (q :: nat).
        case comma_future_class_lookup rows q of None \<Rightarrow> True | Some (flag,slots) \<Rightarrow> flag"} $
        graph_rows |> Envir.beta_norm
      val table_facts = map (#lookup table) indices
      val simplifications = @{thms comma_future_labeled_graph_rows_def comma_future_class_children_def
        comma_future_class_lookup_def comma_future_labeled_output_lookup_def comma_future_ordered_children_def comma_future_edge_def
        list.map list.set map_filter_simps map_of_Cons_code option.case prod.case simp_thms}
      fun prove proposition = Goal.prove context [] [] (HOLogic.mk_Trueprop proposition)
        (fn {context,...} =>
          let
            val lookup_context = put_simpset HOL_basic_ss context |> Simplifier.add_simps table_facts
            val row_context = context |> Simplifier.add_simps simplifications
            val finish = simp_tac row_context THEN_ALL_NEW
              (fn _ => print_tac context "Dead 1905 residual after checked row lookup" THEN no_tac)
          in (simp_tac lookup_context THEN' finish) 1 end)
      fun lookup key =
        let
          val row = (case Inttab.lookup (!selected) key of SOME value => value
            | NONE => error "Dead 1905 requested an unbound class")
          val targets = Graph.slots (#children row)
          val child_fact = prove (HOLogic.mk_eq (children $ nat key,
            HOLogic.mk_list @{typ nat} (map nat targets)))
          val dead_fact = prove (HOLogic.mk_not (live $ nat key))
        in {children=child_fact,dead=dead_fact} end
      val _ = (case #children (the (Inttab.lookup (!selected) 1905)) of
          Graph.Ordered_Children (1571,798) => ()
        | _ => error "Dead 1905 root ports changed")
      val swapped = Exn.capture (fn () => prove (HOLogic.mk_eq (children $ nat 1905,
        HOLogic.mk_list @{typ nat} (map nat [798,1571])))) ()
      val _ = (case swapped of Exn.Exn (ERROR _) => ()
        | Exn.Exn failure => Exn.reraise failure
        | _ => error "Dead 1905 accepted swapped ordered ports")
      fun some value = Const (@{const_name Some}, fastype_of value -->
        Type (@{type_name option},[fastype_of value])) $ value
      val label = HOLogic.mk_prod (nat 1,Graph.terminal 7)
      val output = prove (HOLogic.mk_eq (Graph.output_at $ selected_rows $ nat 1905, some label))
      val ports = HOLogic.mk_prod (Graph.nat_option (SOME 1571),Graph.nat_option (SOME 798))
      val row = HOLogic.mk_prod (@{term False},ports)
      val slots = prove (HOLogic.mk_eq (Graph.class_at $ graph_rows $ nat 1905, some row))
      val issuer = Comma_Future_Dead_Issuer.make context children live lookup 38
      val root = #issue issuer 1905
      val _ = if #issued issuer () = 37 then () else error "Dead 1905 did not issue each class once"
      val _ = #issue issuer 1905
      val _ = if #issued issuer () = 37 then () else error "Dead 1905 did not reuse root"
      val _ = (case Exn.capture (#issue issuer) bound of
          Exn.Exn (ERROR message) => if message = "Dead 1905 requested an unbound class" then ()
            else error "Dead 1905 refused foreign class for another reason"
        | _ => error "Dead 1905 accepted a foreign class")
      val _ = Comma_Proof_Dependency_Audit.require_native_clean context "bounded dead 1905" [root]
      val _ = writeln "Future dead-class root=1905, issued=37"
    val (_,updated_root) = Local_Theory.note
        ((Binding.name "comma_future_dead_1905",[]),[root]) updated
    in #2 (Local_Theory.note ((Binding.name "comma_future_dead_scoped_1905",[]),
      [output,slots,root]) updated_root) end
end
