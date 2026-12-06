(* The hint chooses the partition. Typed reader edges and the selected
   receiver equality are checked from the actual operands at every join. *)
structure Comma_CRT_Synchronized_Replay =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Read = Comma_CRT_Summary_Compare
  structure Hints = Comma_CRT_Cofactor_Hints
  type receiver = int * Read.reader
  type state = {control: Read.reader, summary: Read.reader, receivers: receiver list}

  structure Facts = Table (
    type key = (int * int) * ((int * int) list * int list)
    val ord = prod_ord (prod_ord int_ord int_ord)
      (prod_ord (list_ord (prod_ord int_ord int_ord)) (list_ord int_ord))
  )
  structure Projections = Table (
    type key = int * (int * int) list
    val ord = prod_ord int_ord (list_ord (prod_ord int_ord int_ord))
  )

  val full = [15,7,127,2047]
  val clock = Free ("crt_clock",clockT)
  val target = Free ("receiving_offset",@{typ nat})
  val summaryT = read_type Summary
  val missing = Abs ("clock",clockT,Const (@{const_name None},Term.range_type summaryT))

  fun offset label =
    (case label of Const (name,_) $ value =>
      if name = @{const_name Comma_Summary_Cross} then SOME (snd (HOLogic.dest_number value))
      else if name = @{const_name Comma_Summary_Stop} then NONE
      else error "Unsupported CRT summary control label"
    | _ => error "Malformed CRT summary control label")

  fun make ctxt control_graph summary_graph hints =
    let
      val range = Comma_CRT_Reachable_Labels.make ctxt control_graph
      val memo = Unsynchronized.ref Facts.empty
      val projections = Unsynchronized.ref Projections.empty
      val reused = Unsynchronized.ref 0
      fun choose key read other =
        Const (@{const_name If},HOLogic.boolT --> summaryT --> summaryT --> summaryT) $
          HOLogic.mk_eq (target,nat key) $ read $ other
      fun read ({id,arena,...}: Read.reader) = Thm.term_of (#read (get arena id))
      fun receivers table = lambda target
        (fold_rev (fn (y,node) => choose y (read node)) table missing)
      (* The ground label lookup holds for every clock.  Reuse it on any
         guard within this invocation's fixed receiving summary arena. *)
      fun projection table y =
        let
          val _ = List.app (fn (_,reader: Read.reader) =>
            if #receiving reader then () else error "CRT projection lost receiver orientation") table
          val association = map (apsnd (fn r => #id (r: Read.reader))) table
          val key = (y,association)
          fun issue () =
            let
              val reader = (case AList.lookup (op =) table y of SOME r => r
                | NONE => error "CRT receiving projection has no matching label")
              val next = @{term comma_summary_clock_next} $ clock
              val lhs = receivers table $ nat y $ next |> Envir.beta_norm
              val rhs = read reader $ next |> Envir.beta_norm
              val result = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs))
              val lookup = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
                @{thms if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
                  num.simps simp_thms}
            in Goal.prove ctxt ["crt_clock"] [] result
              (fn {context,...} => SOLVED' (simp_tac lookup) 1) end
        in (case Projections.lookup (!projections) key of SOME proof => proof
          | NONE => let val proof = issue ()
              in projections := Projections.update_new (key,proof) (!projections); proof end)
        end
      fun property ({control,summary,receivers=table}: state) =
        lambda clock (@{term comma_crt_summary_indexed_view} $
          read control $ read summary $ receivers table $ clock)
      fun key ({control,summary,receivers=table}: state) box =
        ((#id control,#id summary),(map (apsnd (fn r => #id r)) table,box))
      fun make_read arena shift id: Read.reader = {id=id,arena=arena,receiving=shift}
      fun active control table =
        let
          val need = map_filter offset (#labels (range (#id (control: Read.reader))))
          fun locate y = (case AList.lookup (op =) table y of
              SOME row => (y,row) | NONE => error "A source crossing lacks a receiver")
        in map locate (sort_distinct int_ord need) end
      fun initial control summary roots =
        let
          val _ = if length (distinct (op =) (map fst roots)) = length roots then ()
            else error "CRT recurrence contains duplicate receiving labels"
          val ctr = make_read control_graph false control
          val output = make_read summary_graph false summary
          val _ = if #kind (Read.node ctr) = Control andalso #kind (Read.node output) = Summary
            then () else error "CRT recurrence operands have wrong types"
          val all_receivers = map (fn (y,id) => (y,make_read summary_graph true id)) roots
        in {control=ctr,summary=output,receivers=active ctr all_receivers}: state end
      fun next_axis ({control,summary,receivers=table}: state) =
        fold (fn (_,reader) => Integer.min (Read.decide reader))
          table (Integer.min (Read.decide control) (Read.decide summary))
      fun issue_reader axis mask reader =
        (case Read.edge_of axis mask reader of
          [(cover,child)] => if cover = mask then child else error "Incomplete CRT cofactor"
        | _ => error "A CRT proof hint merges distinct actual operands")
      fun restrict axis mask ({control,summary,receivers=table}: state) =
        let
          val ctr = issue_reader axis mask control
          val output = issue_reader axis mask summary
          val needed = active ctr table
        in {control=ctr,summary=output,
          receivers=map (apsnd (issue_reader axis mask)) needed}: state end
      fun hint id = (case Inttab.lookup hints id of SOME proof => proof
        | NONE => error "Missing CRT recurrence hint")
      fun edge box (parent: Read.reader) (child: Read.reader) =
        if #id parent = #id child then NONE
        else SOME ((if #receiving parent then Cofactor.receiving_edge else Cofactor.selected_edge)
          ctxt (#arena parent) box (#id parent) (#id child))
      fun lift_offsets box before_table after_table =
        map_filter (fn (y,child) =>
          (case AList.lookup (op =) before_table y of
            SOME parent => edge box parent child
          | NONE => error "CRT cofactor changed its receiving association")) after_table
      fun lift box (parent: state) (child: state) proof =
        let
          val left = map_filter I [edge box (#control parent) (#control child),
            edge box (#summary parent) (#summary child)]
          val ports = lift_offsets box (#receivers parent) (#receivers child)
          val {theorem=label_range,labels} = range (#id (#control child))
          val demanded = sort_distinct int_ord (map_filter offset labels)
          val lookups = maps (fn y => [projection (#receivers parent) y,
            projection (#receivers child) y]) demanded
          val selector = read (#control child) $ clock
          val optionT = fastype_of selector
          val some = Const (@{const_name Some}, label_type Control --> optionT)
          val range_prop = lambda clock (HOLogic.mk_mem
            (selector,HOLogic.mk_set optionT (map (fn label => some $ label) labels)))
          val child_prop = property child
          val parent_prop = property parent
          val claimed = HOLogic.mk_eq (parent_prop $ clock,child_prop $ clock) |> Envir.beta_norm
          val guard = Cofactor.guard box
          val known = @{term comma_crt_box} $ guard
          val membership = HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,known))
          val narrowed = Cofactor.weaken ctxt box full range_prop label_range
          val equal = Goal.prove ctxt ["crt_clock"] [membership] (HOLogic.mk_Trueprop claimed)
            (fn {context,prems} =>
              let
                val edges = map (fn fact => fact OF prems) (left @ ports)
                val selected = edges @ lookups
                val connect = Drule.infer_instantiate context
                  [(("actions",0),Thm.cterm_of context (HOLogic.mk_list (label_type Control) labels))]
                  @{thm comma_crt_summary_indexed_view_transport_range}
                val equality = put_simpset HOL_basic_ss context |> Simplifier.add_simps selected
                val ranges = context |> Simplifier.add_simps
                  @{thms list.set image_insert image_empty}
                val scalar = put_simpset HOL_basic_ss context |> Simplifier.add_simps
                  (@{thms list_all_Nil_iff list_all_Cons_iff comma_summary_control.simps
                    if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
                    num.simps simp_thms} @ selected)
                fun stage message tactic = tactic ORELSE (fn state =>
                  error ("CRT lift: " ^ message ^ "\n" ^ Thm.string_of_thm context state))
              in
                stage "transport rule" (resolve_tac context [connect] 1) THEN
                stage "control edge" (SOLVED' (simp_tac equality) 1) THEN
                stage "current edge" (SOLVED' (simp_tac equality) 1) THEN
                stage "reachable range" (Method.insert_tac context [narrowed OF prems] 1 THEN
                  SOLVED' (asm_full_simp_tac ranges) 1) THEN
                simp_tac scalar 1
              end)
          val result = Read.prove_here ctxt box parent_prop (fn {context,prems} =>
            let val sc = put_simpset HOL_basic_ss context |>
              Simplifier.add_simps [equal OF prems]
            in SOLVED' (simp_tac sc THEN' (TRY o resolve_tac context [proof OF prems])) 1 end)
        in result end
      fun prove state box hint_id =
        let
          val first = next_axis state
          val canonical = map_index (fn (axis,mask) =>
            if axis < first then nth full axis else mask) box
          val identity = key state canonical
          val _ = (case (first < length domains,hint hint_id) of
              (true,Hints.Split (axis,_)) => if axis = first then ()
                else error "CRT hint split changed the next unresolved axis"
            | (false,Hints.Close Hints.Terminal) => ()
            | _ => error "CRT hint does not match the actual recurrence state")
          val proof = (case Facts.lookup (!memo) identity of
              SOME (checked,found) =>
                if checked = hint_id then (reused := !reused+1; found)
                else error "A recurrence state changed its checked hint shape"
            | NONE => let val built = issue state canonical hint_id
              in memo := Facts.update_new (identity,(hint_id,built)) (!memo); built end)
        in Cofactor.weaken ctxt box canonical (property state) proof end
      and issue state box hint_id =
        let val prop = property state in
          (case hint hint_id of
            Hints.Close Hints.Terminal =>
              Read.prove_here ctxt box prop (fn {context,...} =>
                simp_tac (context |> Simplifier.add_simps
                  @{thms comma_crt_summary_indexed_view_def comma_offset_representatives_def}) 1)
          | Hints.Split (axis,parts) =>
              let
                val lane = nth box axis
                fun one (mask,child_hint) =
                  let val active_mask = Read.overlap lane mask in
                    if active_mask = 0 then NONE
                    else
                      let
                        val child = restrict axis active_mask state
                        val region = Read.select box axis active_mask
                        val fact = prove child region child_hint
                      in SOME (active_mask,lift region state child fact) end
                  end
                val arrived = map_filter one parts
              in
                (case arrived of
                  [(only,checked)] => if only = lane then checked
                    else error "CRT recurrence split is incomplete"
                | [] => error "CRT recurrence has an empty guard"
                | _ => Cofactor.join ctxt box axis arrived prop)
              end
          | _ => error "Summary recurrence cannot close on anonymous identity")
        end
      fun check control summary roots hint_id =
        let val built = prove (initial control summary roots) full hint_id
        in {proof=built,issued=Facts.size (!memo),reused= !reused} end
    in check end
  fun smoke ctxt =
    let
      fun decision axis edges = Items [String "branch",Number axis,Items
        (map (fn (mask,node) => Items [Number mask,Number node]) edges)]
      val decisions =
        [Items [String "cross",Number 68],Items [String "cross",Number 2],
         decision 2 [(1,0),(126,1)]]
      val responses =
        [Items [String "summary",Number 0,Number 4],
         Items [String "summary",Number 1,Number 4],
         Items [String "summary",Number 2,Number 4],
         Items [String "summary",Number 0,Number 5],
         decision 0 [(3,1),(12,2)],
         decision 0 [(6,0),(9,1)],
         decision 0 [(6,3),(9,1)]]
      val hints = Inttab.make [(0,Hints.Close Hints.Terminal),
        (1,Hints.Split (2,[(1,0),(126,0)])),
        (2,Hints.Split (0,[(3,1),(12,1)]))]
      val control = materialize ctxt 3 decisions
      val responses_limit = 8
      val summary = materialize ctxt responses_limit responses
      val {proof,issued,...} = make ctxt control summary hints 2 4 [(68,5),(2,5)] 2
      val (compact_control,control_ctxt) = materialize_in true ctxt 3 decisions
      val (compact_summary,compact_ctxt) = materialize_in true control_ctxt responses_limit responses
      fun compact roots = make compact_ctxt compact_control compact_summary hints 2 4 roots 2
      val {proof=named,...} = compact [(68,5),(2,5)]
      val exported = Assumption.export compact_ctxt ctxt named
      val _ = if Thm.prop_of proof aconv Thm.prop_of exported andalso null (Thm.hyps_of exported)
        then () else error "Compact CRT readers changed the exported recurrence"
      val _ = (case Exn.capture compact [(68,5),(2,6)] of
          Exn.Exn (ERROR _) => ()
        | _ => error "Compact CRT readers accepted a changed receiving fork")
      val _ = if issued <= 7 then () else error "Guarded recurrence rebuilt a discharged state"
      val _ = (case Exn.capture (fn () => make ctxt control summary hints 2 4 [(68,5),(2,6)] 2) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT synchronized wrap changed the receiving fork")
      val zero_control = materialize ctxt 3
        [Items [String "cross",Number 0],Items [String "cross",Number 10],
         decision 2 [(1,0),(126,1)]]
      val {proof=zero_dispatch,...} = make ctxt zero_control summary hints 2 4 [(0,5),(10,5)] 2
      val _ = (case Exn.capture (fn () =>
          make ctxt zero_control summary hints 2 4 [(0,5),(10,6)] 2) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT zero/ten dispatch lost its receiving fork")
      val _ = (case Exn.capture (fn () =>
          make ctxt zero_control summary hints 2 4 [(0,6),(10,5)] 2) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT zero/ten dispatch reused a different label binding")
      val _ = (case Exn.capture (fn () =>
          make ctxt zero_control summary hints 2 4 [(0,5),(0,6),(10,5)] 2) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT receiver association accepted a duplicate label")
      val stop = materialize ctxt 1 [Items [String "stop",Number 0]]
      val zero = materialize ctxt 1 [Items [String "summary",Number 0,Number 0]]
      val {proof=stop_proof,...} = make ctxt stop zero hints 0 0 [] 0
      val _ = writeln ("CRT synchronized compact obligations=" ^ Int.toString issued)
    in [exported,zero_dispatch,stop_proof] end
end
