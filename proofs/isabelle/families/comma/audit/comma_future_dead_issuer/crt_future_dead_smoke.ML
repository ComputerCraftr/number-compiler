(* The three declarations below are copied from the actual proposal by their
   original class keys. The balanced table is a checked two-edge local scope;
   this smoke does not claim physical source admission for these classes. *)
structure Comma_Future_Dead_Smoke =
struct
  open Comma_CRT_Proposals
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  fun issue lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    val {proposal,...} = Comma_CRT_Real_Head_Inputs.require (Proof_Context.theory_of ctxt)
    val fields = (case proposal of Object value => value | _ => error "Dead smoke needs proposal object")
    val declarations = (case field "classes" fields of Items rows => rows
      | _ => error "Dead smoke needs proposal classes")
    val _ = if length declarations > 2427 then () else error "Dead smoke misses source classes"
    fun parse key = Graph.parse_row key (nth declarations key)
    val rows = map parse [0,7,2427]
    val _ = (case rows of
        [{key=0,height=0,terminal=0,live=false,children=Graph.No_Children},
         {key=7,height=0,terminal=5,live=false,children=Graph.Ordered_Children (0,2427)},
         {key=2427,height=2,terminal=0,live=false,children=Graph.No_Children}] => ()
      | _ => error "Dead smoke source rows or ordered slots changed")
    val terms = HOLogic.dest_list (Graph.record_terms rows)
    val row_type = fastype_of (hd terms)
    val (table,updated) = Comma_CRT_Balanced_Table.make "crt_dead_smoke_rows" row_type terms lthy
    val context = Local_Theory.target_of updated
    val table_term = #table table
    val nth_row = Const (@{const_name nth},fastype_of table_term --> @{typ nat} --> row_type) $ table_term
    val nat = Comma_CRT_Proposals.nat
    val selected_rows = HOLogic.mk_list row_type (map (fn n => nth_row $ nat n) [0,1,2])
    val graph_rows = Graph.graph_rows_of $ selected_rows
    val children = @{term "comma_future_ordered_children ::
      (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> nat list"} $
      (@{term "comma_future_class_children :: nat comma_future_class_row list \<Rightarrow>
        nat \<Rightarrow> nat option \<times> nat option"} $ graph_rows)
    val live = @{term "\<lambda>(rows :: nat comma_future_class_row list) (q :: nat).
      case comma_future_class_lookup rows q of
      None \<Rightarrow> True | Some (flag,slots) \<Rightarrow> flag"} $ graph_rows |> Envir.beta_norm
    val table_facts = map (#lookup table) [0,1,2]
    val simplifications =
      @{thms comma_future_labeled_graph_rows_def comma_future_class_children_def
        comma_future_class_lookup_def comma_future_ordered_children_def comma_future_edge_def
        list.map list.set map_filter_simps map_of_Cons_code option.case prod.case simp_thms}
    fun prove proposition = Goal.prove context [] [] (HOLogic.mk_Trueprop proposition)
      (fn {context,...} =>
        let
          val lookup_context = put_simpset HOL_basic_ss context |> Simplifier.add_simps table_facts
          val row_context = context |> Simplifier.add_simps simplifications
          val finish = simp_tac row_context THEN_ALL_NEW
            (fn _ => print_tac context "Dead smoke residual after checked row lookup" THEN no_tac)
        in (simp_tac lookup_context THEN' finish) 1 end)
    fun lookup key =
      let
        val targets = (case key of 0 => [] | 7 => [0,2427] | 2427 => []
          | _ => error "Dead smoke requested an unbound source class")
        val child_fact = prove (HOLogic.mk_eq (children $ nat key,
          HOLogic.mk_list @{typ nat} (map nat targets)))
        val dead_fact = prove (HOLogic.mk_not (live $ nat key))
      in {children=child_fact,dead=dead_fact} end
    val issuer = Comma_Future_Dead_Issuer.make context children live lookup 3
    val root = #issue issuer 7
    val _ = #issue issuer 0
    val _ = if #issued issuer () = 3 then () else error "Dead-class memo did not share its leaf"
    val swapped = Exn.capture (fn () => prove (HOLogic.mk_eq (children $ nat 7,
      HOLogic.mk_list @{typ nat} (map nat [2427,0])))) ()
    val _ = (case swapped of Exn.Exn (ERROR _) => ()
      | Exn.Exn failure => Exn.reraise failure
      | _ => error "Dead smoke accepted swapped physical slots")
    val cycle_children = @{term "\<lambda>q::nat. [q]"}
    val cycle_live = @{term "\<lambda>q::nat. False"}
    fun cycle_lookup key =
      let val child_fact = Goal.prove context [] [] (HOLogic.mk_Trueprop
            (HOLogic.mk_eq (cycle_children $ nat key,HOLogic.mk_list @{typ nat} [nat key])))
            (fn {context,...} => SOLVED' (simp_tac context) 1)
          val dead_fact = Goal.prove context [] [] (HOLogic.mk_Trueprop
            (HOLogic.mk_not (cycle_live $ nat key)))
            (fn {context,...} => SOLVED' (simp_tac context) 1)
      in {children=child_fact,dead=dead_fact} end
    val cyclic = Comma_Future_Dead_Issuer.make context cycle_children cycle_live cycle_lookup 2
    val _ = (case Exn.capture (#issue cyclic) 0 of
        Exn.Exn (ERROR message) => if message = "Dead-class graph contains a cycle" then ()
          else error "Dead smoke refused cycle for a different reason"
      | _ => error "Dead smoke accepted a cyclic successor")
    val _ = Comma_Proof_Dependency_Audit.require_native_clean context
      "actual dead class compositional smoke" [root]
    val _ = writeln "Future dead-class smoke root=7, ordered children=0/2427, issued=3"
  in #2 (Local_Theory.note ((Binding.name "comma_future_dead_actual_smoke",[]),[root]) updated) end
end
