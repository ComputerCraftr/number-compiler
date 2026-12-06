(* Compile the selected source and receiving readers into one proof arena.
   Selector residues and typed control leaves occupy separate code spaces. *)
structure Comma_CRT_Entry_Mux =
struct
  open Comma_CRT_Proposals
  open Comma_CRT_Source_Charts
  structure Arena = Comma_CRT_MDD_Arena
  structure Compare = Comma_CRT_Summary_Compare
  structure Source = Comma_CRT_Source_Read

  structure Link_Keys = Table (type key = term * term * int list
    val ord = prod_ord Term_Ord.fast_term_ord (prod_ord Term_Ord.fast_term_ord (list_ord int_ord))
      |> (fn order => fn ((origin,target,box),(origin',target',box')) =>
          order ((origin,(target,box)),(origin',(target',box')))))
  structure Links = Theory_Data
  (
    type T = thm Link_Keys.table
    val empty = Link_Keys.empty
    fun merge tables = Link_Keys.merge (fn (a,b) => Thm.eq_thm_prop (a,b)) tables
  )

  fun receiving thy (origin,target,box) =
    Link_Keys.lookup (Links.get thy) (chart_term origin,chart_term target,box)

  fun check name positions lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val {graph,...} = Comma_CRT_Future_Head_Registry.require thy
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
      fun object (Object fields) = fields
        | object _ = error "Expected a physical source record"
      val source = object (field "source_control" (object proposal))
      val bindings = (case field "bindings" source of Items rows => rows
        | _ => error "Missing physical source bindings")
      fun binding (Items (String _ :: source :: Number root :: details)) =
            (chart_term (chart source),(root,details))
        | binding _ = error "Malformed physical source binding"
      val charts = fold (Termtab.update_new o binding) bindings Termtab.empty
      fun reader chart = (case Termtab.lookup charts (chart_term chart) of
        SOME record => record | NONE => error "Missing Entry receiving chart")
      val arena = Arena.create domains
      val known = Unsynchronized.ref Inttab.empty
      val control_labels = Unsynchronized.ref Termtab.empty
      fun selector_code residue = 2 * (residue + 1)
      fun control_code term =
        (case Termtab.lookup (!control_labels) term of
          SOME code => code
        | NONE =>
            let val code = 2 * Termtab.size (!control_labels) + 1
                val _ = control_labels := Termtab.update_new (term,code) (!control_labels)
            in code end)
      fun intern id =
        (case Inttab.lookup (!known) id of
          SOME root => root
        | NONE =>
            let
              val {kind,shape,...} = get graph id
              val root = (case shape of
                Literal term =>
                  let val code = (case kind of
                      Selector => selector_code (snd (HOLogic.dest_number term))
                    | Control => control_code term
                    | _ => error "Unexpected Entry receiving response sort")
                  in Arena.action_some arena (code-1) end
              | Decision (axis,edges) =>
                  let
                    fun child slot =
                      let
                        val bit = IntInf.toInt (IntInf.<< (1,Word.fromInt slot))
                      in case filter (fn (mask,_) => Compare.overlap mask bit <> 0) edges of
                        [(_,target)] => intern target
                      | _ => error "Entry receiver has an ambiguous local lane"
                      end
                  in Arena.action_branch arena axis (map child (0 upto (nth domains axis - 1))) end)
              val _ = known := Inttab.update_new (id,root) (!known)
            in root end)
      fun bind pos =
        let
          val (parent,details) = reader pos
          val (displacement,selector,arms) = (case details of
              [Number displacement,Number selector,Items arms] => (displacement,selector,arms)
            | _ => error "Expected an Entry selector binding")
          fun target (Items [Number residue,record]) =
                let val owned = chart record
                in case (pos,owned) of (Entry (f,0,_), Near (g,0,_)) =>
                    if f = g then (residue,owned,intern (fst (reader owned)))
                    else error "Entry selects a different physical sector"
                  | _ => error "Entry arm is outside the local chart" end
            | target _ = error "Malformed Entry residue arm"
          val receiving = map target arms
          val root = intern selector
          val expected = intern parent
          val fallback = Arena.action_none arena
          val ordered = map (fn (residue,_,child) => (selector_code residue,child)) receiving
          val support = sort int_ord (Arena.action_support arena root)
          val _ = if sort int_ord (map fst ordered) = support
            then () else error "Entry selector has a missing or duplicated arm"
          val bound = Arena.bind_action_to_action arena root fallback ordered
          val index = Arena.action_index arena
          val _ = if index bound = index expected then ()
            else error "Entry mux result does not match the proposed reader"
          val key = (index root,index fallback,map (apsnd index) ordered)
          val receiving_charts = map (fn (residue,owned,_) => (residue,owned)) receiving
          val sources = parent :: selector :: map (fn (_,owned,_) => fst (reader owned)) receiving
        in {position=pos,displacement=displacement,selector=selector,origin=parent,key=key,receiving=receiving_charts,
            sources=sources} end
      val _ = if not (null positions) andalso length positions = length (distinct (op =) positions)
        then () else error "Entry mux requires distinct physical source roots"
      val targets = map bind positions
      val nodes = Arena.node_count arena
      val _ = Comma_Proof_Profile.report ("CRT Entry mux prepare roots=" ^
        Int.toString (length targets) ^ " nodes=" ^ Int.toString nodes)
      val ({check,stats,table,radices,lookup,bound,selected_edge,...},scope) =
        Comma_CRT_MDD_Mux_Replay.make name arena lthy
      val binder_context = Local_Theory.target_of scope
      fun number id = (case Inttab.lookup (!known) id of
          SOME root => Arena.action_index arena root
        | NONE => error "The named reader is outside the frozen Entry mux")
      val {prove,respond,stats=binding_count} = Comma_CRT_Entry_Reader_Binding.make binder_context graph number
        {table=table,radices=radices,lookup=lookup,bound=bound,selected_edge=selected_edge}
        (!control_labels)
      val prepared = Comma_CRT_Entry_Guard.prepare ctxt
      val orders = Comma_CRT_Entry_Guard.issued_orders prepared
      fun order displacement = (case AList.lookup (op =) orders displacement of
        SOME n => n | NONE => error "Unlicensed physical Entry displacement")
      val {move,...} = Source.source ctxt prepared
      fun require_target expected outcome =
        (case outcome of Source.Step (SOME actual,proof) =>
          if actual = expected then proof else error "Entry arm has a different physical target"
        | _ => error "Entry arm does not have a single checked physical target")
      fun verify {position,displacement,selector,origin,key,receiving,sources} =
        let
          val remaining = Unsynchronized.ref 250
          fun reserve () = if !remaining > 0 then remaining := !remaining - 1
            else error "Structural Entry mux comparison budget exhausted"
          val mux = check reserve key
          val {proof,leaves} = Comma_CRT_Full_Selector.issue ctxt prepared graph
            displacement (order displacement) selector
          fun local_edges masks id =
            (case #shape (get graph id) of
              Literal residue => [(masks,snd (HOLogic.dest_number residue))]
            | Decision (axis,edges) =>
                maps (fn (mask,child) =>
                  let val common = Compare.overlap mask (nth masks axis)
                  in if common = 0 then [] else local_edges (Compare.select masks axis common) child end)
                  edges)
          fun target_of residue = (case AList.lookup (op =) receiving residue of
            SOME known => known | NONE => error "Checked Entry residue lacks a receiving chart")
          fun physical (masks,residue) = require_target (target_of residue) (move masks position)
          val regions = local_edges Comma_CRT_Full_Selector.full selector
          val physical_equations = map physical regions
          val _ = if length regions = leaves then () else error "Physical Entry arm coverage changed"
          val _ = (case (regions,receiving) of ((masks,_)::_,(_,wrong)::(_,other)::_) =>
              let
                val outcome = move masks position
                val wrong_target = (case outcome of Source.Step (SOME found,_) =>
                   if found = wrong then other else wrong
                 | _ => error "Missing physical negative control root")
                val verdict = try (require_target wrong_target) outcome
              in if is_none verdict then () else error "Accepted a mismatched physical Entry arm" end
            | _ => error "Missing distinct Entry receiver controls")
          val {claims,hits,last_ports} = stats ()
          val _ = Comma_Proof_Profile.report ("CRT Entry mux checked selector arms=" ^
            Int.toString leaves ^ " local_claims=" ^ Int.toString (250 - !remaining) ^
            " shared_claims=" ^ Int.toString claims ^ " hits=" ^ Int.toString hits ^
            " last_ports=" ^ Int.toString last_ports)
          val typed = map prove sources
          fun consuming (box,residue) =
            let
              val selected = Comma_CRT_Entry_Guard.issue ctxt prepared displacement
                (order displacement) box residue
              fun receive receiver = respond {mux=mux,selector=selector,origin=origin,receiver=receiver,
                clock_selector=proof,selector_value=selected,box=box,residue=residue}
              val receiver = fst (reader (target_of residue))
              val equal = receive receiver
            in (receiver,receive,((chart_term position,chart_term (target_of residue),box),equal)) end
          val issued = map consuming regions
          val _ = (case issued of (receiver,read,_) :: _ =>
              (case get_first (fn (other,_,_) =>
                  if number other <> number receiver then SOME other else NONE) issued of
                SOME wrong => if is_none (try read wrong) then ()
                    else error "Typed Entry accepted a different ordered readout"
              | NONE => error "Missing distinct typed Entry receiving responses")
            | [] => error "Empty typed Entry query")
          val links = map #3 issued
          val receiving_equalities = map snd links
          val _ = Comma_Proof_Profile.report ("CRT bound typed Entry ports=" ^
            Int.toString (length typed) ^ " issued=" ^ Int.toString (binding_count ()) ^
            " authorized_receivers=" ^ Int.toString (length receiving_equalities))
        in (mux :: proof :: physical_equations @ receiving_equalities,links) end
      val (facts,links) = split_list (map verify targets)
      val table = fold Link_Keys.update_new (flat links) (Links.get thy)
      val published = Local_Theory.background_theory (Links.put table) scope
    in (flat facts,published) end
end
