(* The hint chooses the partition. Typed reader edges and the selected
   receiver equality are checked from the actual operands at every join. *)
structure Comma_CRT_Synchronized_Replay =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Read = Comma_CRT_Summary_Compare
  structure Region = Comma_CRT_Guard_Union
  type receiver = int * Read.reader
  type state = {control: Read.reader, summary: Read.reader, receivers: receiver list}

  structure Facts = Table (
    type key = int * int list
    val ord = prod_ord int_ord (list_ord int_ord)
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

  fun choose resultT key read other =
    Const (@{const_name If},HOLogic.boolT --> resultT --> resultT --> resultT) $
      HOLogic.mk_eq (target,nat key) $ read $ other

  fun encoded_scope_entries boxes =
    let
      val entryT = @{typ "nat \<times> comma_summary_clock set"}
      val entries = map (fn (y,rectangles) =>
        HOLogic.mk_prod (nat y,Region.region rectangles)) boxes
    in HOLogic.mk_list entryT entries end

  type scope_boxes = (int * int list list) list
  structure Prepared_Scope:
  sig
    type t
    val prepare: local_theory -> term -> thm -> scope_boxes -> t
    val unpack: t -> term * thm * scope_boxes
  end =
  struct
    datatype t = Prepared of {scope: term, definition: thm, boxes: scope_boxes}

    fun prepare lthy local_scope local_definition boxes =
      let
        val _ = if length (distinct (op =) (map fst boxes)) = length boxes then ()
          else error "CRT receiving region has duplicate labels"
        val _ = List.app (fn (_,rectangles) =>
          List.app (fn rectangle => ignore (Cofactor.guard rectangle)) rectangles) boxes
        val morphism = Local_Theory.target_morphism lthy
        val scope = Morphism.term morphism local_scope
        val definition = Morphism.thm morphism local_definition
        val entries = encoded_scope_entries boxes
        val raw_scope = @{term comma_crt_receiving_scope} $ entries
        val expected = Logic.mk_equals (scope,raw_scope)
        val _ = if fastype_of scope = fastype_of raw_scope andalso
            Thm.prop_of definition aconv expected andalso
            Thm.nprems_of definition = 0 andalso null (Thm.hyps_of definition) andalso
            null (Thm_Deps.all_oracles [definition]) andalso
            not (Thm_Deps.has_skip_proof [definition]) then ()
          else error "CRT named receiving scope is not the exact checked region definition"
      in Prepared {scope=scope,definition=definition,boxes=boxes} end

    fun unpack (Prepared {scope,definition,boxes}) = (scope,definition,boxes)
  end

  val prepare_named_scope = Prepared_Scope.prepare

  fun reject_wrong_named_scope lthy named definition boxes =
    let
      val wrong = (case boxes of
          (offset,(mask::tail)::rest) :: remaining =>
            (offset,((if mask = 1 then 2 else 1)::tail)::rest)::remaining
        | _ => error "CRT wrong-scope regression requires a nonempty first rectangle")
      val result = Exn.capture
        (fn () => prepare_named_scope lthy named definition wrong) ()
    in (case result of
      Exn.Exn (ERROR _) => ()
    | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "CRT named receiving scope accepted a changed rectangle") end

  fun prepare_regions boxes =
    let
      val _ = if length (distinct (op =) (map fst boxes)) = length boxes then ()
        else error "CRT receiving region has duplicate labels"
      val entries = encoded_scope_entries boxes
      val scope = @{term comma_crt_receiving_scope} $ entries
    in (scope,boxes) end

  (* All memoized facts below are scoped to these exact arenas, roots, and
     labelled receivers. Boxes remain part of every checked proof key. *)
  fun make_regions receiving_scope named_definition ctxt control_graph summary_graph limit initial_boxes =
    let
      val control_edges = Cofactor.make_edges ctxt control_graph
      val _ = if limit > 0 then () else error "CRT recurrence limit must be positive"
      val _ = if null initial_boxes then error "CRT recurrence has no guards" else ()
      val _ = List.app (fn box => ignore (Cofactor.guard box)) initial_boxes
      fun read ({id,arena,...}: Read.reader) = Thm.term_of (#read (get arena id))
      fun receivers table = lambda target
        (fold_rev (fn (y,node) => choose summaryT y (read node)) table missing)
      val regions = Option.map fst receiving_scope
      val region_boxes = Option.map snd receiving_scope
      val scope_data = Option.map (fn (scope,_) =>
        let
          val raw_scope = (case named_definition of
            SOME definition => Thm.term_of (Thm.rhs_of definition)
          | NONE => scope)
          val (head,entries) = Term.dest_comb raw_scope
          val _ = if head aconv @{term comma_crt_receiving_scope} then ()
            else error "CRT receiving scope has an unexpected constructor"
        in (raw_scope,entries) end) receiving_scope
      val scope_projections = Unsynchronized.ref
        (Inttab.empty: (int list list * term * thm) Inttab.table)
      val scope_projection_issued = Unsynchronized.ref 0
      val scope_projection_reused = Unsynchronized.ref 0
      fun bind context inputs rule = Drule.infer_instantiate context
        (map (fn (key,t) => ((key,0),Thm.cterm_of context t)) inputs) rule
      fun lookup_simps context = put_simpset HOL_basic_ss context |> Simplifier.add_simps
        @{thms if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
          num.simps simp_thms}
      (* The ground label lookup holds for every clock.  Reuse it on any
         guard within this invocation's fixed receiving summary arena. *)
      fun projection table y =
        let
          val reader = (case AList.lookup (op =) table y of SOME r => r
            | NONE => error "CRT receiving projection has no matching label")
          val next = @{term comma_summary_clock_next} $ clock
          val lhs = receivers table $ nat y $ next |> Envir.beta_norm
          val rhs = Read.expression reader clock |> Envir.beta_norm
          val result = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs))
          val lookup = lookup_simps ctxt
        in Goal.prove ctxt ["crt_clock"] [] result
          (fn {context,...} => SOLVED' (simp_tac lookup) 1) end
      fun receiving_projection y =
        (case Inttab.lookup (!scope_projections) y of
          SOME cached =>
            (scope_projection_reused := !scope_projection_reused + 1; cached)
        | NONE =>
            let
              val boxes = (case AList.lookup (op =) (the region_boxes) y of
                SOME valid => valid
              | NONE => error "CRT receiving projection has no matching label")
              val (_,entries) = the scope_data
              val scope = the regions
              val region = Region.region boxes
              val result = HOLogic.mk_Trueprop
                (HOLogic.mk_eq (scope $ nat y,region))
              val lookup_goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
                (Const (@{const_name map_of}, fastype_of entries --> @{typ nat} -->
                  Type (@{type_name option},[fastype_of region])) $ entries $ nat y,
                  Const (@{const_name Some}, fastype_of region -->
                    Type (@{type_name option},[fastype_of region])) $ region))
              val lookup_fact = Goal.prove ctxt [] [] lookup_goal (fn {context,...} =>
                SOLVED' (simp_tac (lookup_simps context |> Simplifier.add_simps
                  @{thms map_of_Cons_code})) 1)
              val selected = Drule.infer_instantiate ctxt
                [(("entries",0),Thm.cterm_of ctxt entries),
                 (("y",0),Thm.cterm_of ctxt (nat y)),
                 (("region",0),Thm.cterm_of ctxt region)]
                @{thm comma_crt_receiving_scope_project}
              val raw_projection = selected OF [lookup_fact]
              val fact = (case named_definition of
                NONE => raw_projection
              | SOME definition =>
                  let
                    val at = Thm.combination definition
                      (Thm.reflexive (Thm.cterm_of ctxt (nat y)))
                    val projected = Thm.transitive at (mk_meta_eq raw_projection)
                  in projected RS @{thm meta_eq_to_obj_eq} end)
              val expected_projection = HOLogic.mk_Trueprop (HOLogic.mk_eq
                (scope $ nat y,region))
              val _ = if Thm.prop_of fact aconv expected_projection andalso
                  Thm.nprems_of fact = 0 andalso null (Thm.hyps_of fact) then ()
                else error "CRT receiving projection changed its named target"
              val cached = (boxes,region,fact)
              val _ = scope_projections := Inttab.update_new (y,cached) (!scope_projections)
              val _ = scope_projection_issued := !scope_projection_issued + 1
            in cached end)
      fun property ({control,summary,receivers=table}: state) =
        lambda clock (@{term comma_crt_summary_indexed_view} $
          read control $ read summary $ receivers table $ clock)
      fun make_read arena shift id: Read.reader = {id=id,arena=arena,receiving=shift}
      fun initial control summary roots =
        let
          val _ = if length (distinct (op =) (map fst roots)) = length roots then ()
            else error "CRT recurrence contains duplicate receiving labels"
          val ctr = make_read control_graph false control
          val output = make_read summary_graph false summary
          val _ = if #kind (Read.node ctr) = Control andalso #kind (Read.node output) = Summary
            then () else error "CRT recurrence operands have wrong types"
          val all_receivers = map (fn (y,id) => (y,make_read summary_graph true id)) roots
        in {control=ctr,summary=output,receivers=all_receivers}: state end
      (* Keep the summary and labelled receiver fixed while resolving the
         control. Opening other ports before the selector is known forces a
         product of responders whose values are never jointly demanded. *)
      fun check_control control summary roots =
        let
          val state = initial control summary roots
          val current = #summary state
          val table = #receivers state
          val summary_scope = Read.summary_scope ctxt summary_graph
          val stopped = Unsynchronized.ref Inttab.empty
          val crossings = Unsynchronized.ref Inttab.empty
          val checked = Unsynchronized.ref Facts.empty
          val projections = Unsynchronized.ref Inttab.empty
          val receiving = Unsynchronized.ref 0
          val closure_count = Unsynchronized.ref 0
          val reused = Unsynchronized.ref 0
          val receiving_hits = Unsynchronized.ref 0
          val control_count = Unsynchronized.ref 0
          val active_stage = Unsynchronized.ref "control_composition"
          val active_started = Unsynchronized.ref (NONE: Time.time option)
          val profile = Comma_Proof_Profile.make_stage_totals "crt_synchronized"
            ["comparison", "closure_rotate", "control_composition"]
          val invocation_started = Time.now ()
          fun timed stage work =
            let
              val previous = !active_stage
              val previous_started = !active_started
              val _ = active_stage := stage
              val _ = active_started := SOME (Time.now ())
              val result = Exn.capture
                (fn () => Comma_Proof_Profile.time_stage profile stage work) ()
              val _ = active_stage := previous
              val _ = active_started := previous_started
            in Exn.release result end
          fun progress () =
            let val obligations = !control_count + !receiving + !closure_count
            in if Comma_Proof_Profile.enabled () andalso obligations > 0 andalso
                obligations mod 256 = 0 then
              Comma_Proof_Profile.report
                ("crt_synchronized stage=" ^ !active_stage ^
                 " obligations=" ^ Int.toString obligations ^
                 " issued=" ^ Int.toString (!control_count) ^
                 " compared=" ^ Int.toString (!receiving) ^
                 " closure_rotate=" ^ Int.toString (!closure_count) ^
                 " reused=" ^ Int.toString (!reused) ^
                 " receiving_reused=" ^ Int.toString (!receiving_hits) ^
                 " scope_projection_issued=" ^ Int.toString (!scope_projection_issued) ^
                 " scope_projection_reused=" ^ Int.toString (!scope_projection_reused) ^
                 " active_ms=" ^ LargeInt.toString
                   (case !active_started of NONE => 0
                    | SOME started => Time.toMilliseconds (Time.- (Time.now (),started))) ^
                 " elapsed_ms=" ^ LargeInt.toString
                   (Time.toMilliseconds (Time.- (Time.now (), invocation_started))) ^
                 " " ^ Comma_Proof_Profile.stage_profile_stats profile)
            else () end
          fun charge counter () =
            if !control_count + !receiving + !closure_count < limit then
              (counter := !counter+1; progress ())
            else error "CRT recurrence exceeds its control and receiving obligation budget"
          fun compare cache key build box = timed "comparison" (fn () =>
            let
              val verify = (case Inttab.lookup (!cache) key of SOME ready => ready
                | NONE => let val ready = build ()
                  in cache := Inttab.update_new (key,ready) (!cache); ready end)
              val {proof,reused,...} = verify box
              val _ = receiving_hits := !receiving_hits+reused
            in proof end)
          fun lookup y =
            (case Inttab.lookup (!projections) y of SOME proof => proof
              | NONE => let val proof = projection table y
                in projections := Inttab.update_new (y,proof) (!projections); proof end)
          fun row selected = property {control=selected,summary=current,receivers=table}
          fun closure selected scope =
            lambda clock (@{term comma_crt_receiving_closed} $ read selected $ scope $ clock)
          fun view selected =
            (case regions of NONE => row selected
            | SOME scope => lambda clock (HOLogic.mk_conj
                (row selected $ clock,closure selected scope $ clock)))
          fun stop box label =
            (case label of Const (name,_) $ terminal =>
              if name <> @{const_name Comma_Summary_Stop} then
                error "Unsupported CRT stopping outcome"
              else
                let
                  val code = (case terminal of Const (name,_) =>
                      if name = @{const_name Comma_Terminal_Landmine} then 0
                      else error "Unsupported CRT stopping terminal"
                    | Const (name,_) $ d =>
                        if name = @{const_name Comma_Terminal_Fork}
                        then snd (HOLogic.dest_number d) else error "Invalid CRT fork"
                    | _ => error "Malformed CRT stopping payload")
                  fun build () = #stop summary_scope (charge receiving) (#id current) code
                in compare stopped code build box end
            | _ => error "Malformed CRT stopping outcome")
          fun finish_row selected box label =
            Read.prove_here ctxt box (row selected) (fn {context,prems} =>
              let
                val only = resolve_tac context @{thms refl} 1
                val common = [("control",read selected),("current",read current),
                  ("receiving",receivers table),("c",clock)]
              in (case offset label of
                SOME y =>
                  let
                    val incoming = (case AList.lookup (op =) table y of SOME reader => reader
                      | NONE => error "A selected crossing lacks its exact receiver")
                    val proof = compare crossings (#id incoming)
                      (fn () => #under summary_scope (charge receiving) (#id current) (#id incoming)) box
                    val rule = bind context (("y",nat y)::("child",read incoming)::common)
                      @{thm comma_crt_summary_indexed_view_cross}
                    val representatives = context |> Simplifier.add_simps
                      @{thms comma_offset_representatives_def}
                  in resolve_tac context [rule] 1 THEN only THEN
                    SOLVED' (simp_tac representatives) 1 THEN
                    resolve_tac context [proof OF prems] 1 THEN
                    resolve_tac context [lookup y] 1
                  end
              | NONE =>
                  let
                    val Const (_,_) $ terminal = label
                    val proof = stop box label
                    val rule = bind context (("terminal",terminal)::common)
                      @{thm comma_crt_summary_indexed_view_stop}
                  in resolve_tac context [rule] 1 THEN only THEN resolve_tac context [proof OF prems] 1 end)
              end)
          fun finish_closure selected box label scope = timed "closure_rotate" (fn () =>
            Read.prove_here ctxt box (closure selected scope) (fn {context,prems} =>
              let
                val common = [("control",read selected),("regions",scope),("c",clock)]
                val select_literal = resolve_tac context @{thms refl} 1
              in (case offset label of
                NONE =>
                  let
                    val Const (_,_) $ terminal = label
                    val rule = bind context (("terminal",terminal)::common)
                      @{thm comma_crt_receiving_closed_stop}
                  in resolve_tac context [rule] 1 THEN select_literal end
              | SOME y =>
                  let
                    val (boxes,region,projection_fact) = receiving_projection y
                    val inside = Region.cover_receiving_counted (charge closure_count) ctxt box boxes OF prems
                    val rule = bind context (("y",nat y)::("region",region)::common)
                      @{thm comma_crt_receiving_closed_cross_project}
                  in resolve_tac context [rule] 1 THEN select_literal THEN
                    resolve_tac context [projection_fact] 1 THEN
                    resolve_tac context [inside] 1 end)
              end))

          fun finish selected box label =
            let val row_proof = finish_row selected box label in
              (case regions of NONE => row_proof
              | SOME scope =>
                  let val closure_proof = finish_closure selected box label scope
                  in Read.prove_here ctxt box (view selected) (fn {context,prems} =>
                    resolve_tac context @{thms conjI} 1 THEN
                    resolve_tac context [row_proof OF prems] 1 THEN
                    resolve_tac context [closure_proof OF prems] 1)
                  end)
            end
          fun prove box selected =
            let
              val identity = (#id (selected: Read.reader),box)
            in (case Facts.lookup (!checked) identity of
              SOME fact => (reused := !reused+1; fact)
            | NONE =>
                let
                  val _ = charge control_count ()
                  val fact = issue box selected
                  val _ = checked := Facts.update_new (identity,fact) (!checked)
                in fact end)
            end
          and issue box selected =
            (case #shape (Read.node selected) of Literal label => finish selected box label
            | Decision (axis,_) =>
              let
                val lane = nth box axis
                fun part (mask,child) =
                  let
                    val section = Read.select box axis mask
                    val equality = #selected control_edges section
                      (#id selected) (#id child)
                    val fact = prove section child
                  val proof = timed "control_composition" (fn () =>
                    Read.prove_here ctxt section (view selected) (fn {context,prems} =>
                      let
                        val bindings = [("parent",read selected),("child",read child),
                          ("current",read current),("receiving",receivers table),("c",clock)]
                        val rule = (case regions of NONE =>
                            bind context bindings @{thm comma_crt_summary_indexed_view_control}
                          | SOME scope => bind context (("regions",scope)::bindings)
                              @{thm comma_crt_receiving_closed_control})
                        val aligned = rule OF [equality OF prems]
                      in resolve_tac context [@{thm iffD2} OF [aligned, fact OF prems]] 1 end))
                  in (mask,proof) end
                val parts = map part (Read.edge_of axis lane selected)
              in (case parts of
                [(only,proof)] => if only = lane then proof
                  else error "A selected CRT control edge did not cover its guard"
              | [] => error "CRT control has an empty guard"
              | _ => timed "control_composition"
                  (fn () => Cofactor.join ctxt box axis parts (view selected)))
              end)
          val proofs = map (fn box => prove box (#control state)) initial_boxes
          val elapsed = Time.toMilliseconds (Time.- (Time.now (),invocation_started))
          val _ = Comma_Proof_Profile.report
            ("crt_synchronized stage=complete obligations=" ^
             Int.toString (!control_count + !receiving + !closure_count) ^
             " issued=" ^ Int.toString (!control_count) ^
             " compared=" ^ Int.toString (!receiving) ^
             " closure_rotate=" ^ Int.toString (!closure_count) ^
             " reused=" ^ Int.toString (!reused) ^
             " receiving_reused=" ^ Int.toString (!receiving_hits) ^
             " scope_projection_issued=" ^ Int.toString (!scope_projection_issued) ^
             " scope_projection_reused=" ^ Int.toString (!scope_projection_reused) ^
             " elapsed_ms=" ^ LargeInt.toString elapsed ^ " " ^
             Comma_Proof_Profile.stage_profile_stats profile)
        in {proofs=proofs,issued= !control_count,receiving= !receiving,closure= !closure_count,
          reused= !reused,receiving_reused= !receiving_hits,
          scope_projection_issued= !scope_projection_issued,
          scope_projection_reused= !scope_projection_reused} end
    in check_control end

  fun make_guards ctxt = make_regions NONE NONE ctxt

  fun make_closed_guards regions = make_regions (SOME (prepare_regions regions)) NONE

  fun make_closed_guards_named prepared lthy =
    let val (scope,definition,boxes) = Prepared_Scope.unpack prepared
    in make_regions (SOME (scope,boxes)) (SOME definition)
      (Local_Theory.target_of lthy) end

  (* The unrestricted clock domain is closed under rotation. The checked
     row already proves Cross labels are representatives, so one transport
     per row replaces coverage checks on the individual control leaves. *)
  fun make_full_guards ctxt control_graph summary_graph limit boxes control summary roots =
    let
      val {proofs,issued,receiving,reused,receiving_reused,...} =
        make_guards ctxt control_graph summary_graph limit boxes control summary roots
      val closed = map (fn proof => proof RS @{thm comma_crt_full_receiving_view}) proofs
    in {proofs=closed,issued=issued,receiving=receiving,closure=0,reused=reused,
      receiving_reused=receiving_reused} end

  val representative_offsets = @{thm comma_offset_representatives_def}
    |> Thm.concl_of |> HOLogic.dest_Trueprop |> HOLogic.dest_eq |> snd
    |> HOLogic.dest_list |> map (snd o HOLogic.dest_number)

  fun make_batched_guards regions ctxt control_graph summary_graph =
    if regions = map (fn y => (y,[full])) representative_offsets then
      let
        val (scope,_) = prepare_regions regions
        val unfold = put_simpset HOL_basic_ss ctxt |>
          Simplifier.add_simps @{thms list.map comma_offset_representatives_def}
        val full_scope = Simplifier.simplify unfold @{thm comma_crt_complete_receiving_scope}
        val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (scope,@{term comma_crt_full_receiving_scope}))
        val exact = Goal.prove ctxt [] [] goal (fn {context,...} =>
          resolve_tac context [full_scope] 1)
        val restore = @{thm comma_crt_receiving_view_scope} OF [exact]
        fun check limit boxes control summary roots =
          let val {proofs,issued,receiving,closure,reused,receiving_reused} =
            make_full_guards ctxt control_graph summary_graph limit boxes control summary roots
          in {proofs=map (fn proof => restore OF [proof]) proofs,issued=issued,
            receiving=receiving,closure=closure,reused=reused,receiving_reused=receiving_reused,
            scope_projection_issued=0,scope_projection_reused=0} end
      in check end
    else make_closed_guards regions ctxt control_graph summary_graph

  fun make_guarded ctxt control_graph summary_graph limit box control summary roots =
    let
      val {proofs,issued,receiving,reused,receiving_reused,...} =
        make_guards ctxt control_graph summary_graph limit [box] control summary roots
      val proof = (case proofs of [one] => one | _ => error "CRT recurrence lost its single guard")
    in {proof=proof,issued=issued,receiving=receiving,reused=reused,
      receiving_reused=receiving_reused} end

  fun make ctxt control_graph summary_graph =
    make_guarded ctxt control_graph summary_graph 100000 full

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
      val control = materialize ctxt 3 decisions
      val responses_limit = 8
      val summary = materialize ctxt responses_limit responses
      val shared_summary = Read.summary_scope ctxt summary
      val edge_first = #under shared_summary (K ()) 4 5 full
      val first_stats = #stats shared_summary ()
      val edge_second = #under shared_summary
        (fn () => error "Repeated CRT comparison charged a new proof") 4 5 full
      val second_stats = #stats shared_summary ()
      val _ = if first_stats = second_stats andalso #issued first_stats > 0
          andalso #issued edge_first > 0 andalso #issued edge_second = 0
          andalso #reused edge_second > 0
          andalso Thm.prop_of (#proof edge_first) aconv Thm.prop_of (#proof edge_second)
        then () else error "CRT repeated comparison did not reuse its exact guarded proof"
      val _ = (case Exn.capture (fn () => #under shared_summary (K ()) 4 6 full) () of
          Exn.Exn (ERROR _) => () | _ => error "CRT shared summary scope accepted a wrong terminal")
      val _ = (case Exn.capture (fn () => #under shared_summary (K ()) 4 999 full) () of
          Exn.Exn (ERROR _) => () | _ => error "CRT shared summary scope accepted a foreign reader")
      val _ = writeln ("CRT shared comparison issued=" ^ Int.toString (#issued edge_first) ^
        " repeated_issued=" ^ Int.toString (#issued edge_second) ^
        " repeated_reused=" ^ Int.toString (#reused edge_second))
      val {proof,issued,receiving_reused,...} = make ctxt control summary 2 4 [(68,5),(2,5)]
      val {proofs=[full_row],closure=0,...} =
        make_full_guards ctxt control summary 40 [full] 2 4 [(68,5),(2,5)]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "Complete CRT receiving domain" [full_row]
      val _ = (case Exn.capture (fn () =>
            make_full_guards ctxt control summary 40 [full] 2 4 [(68,5),(2,6)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "Complete CRT domain accepted a changed receiver")
      val complete_regions = map (fn y => (y,[full])) representative_offsets
      val {proofs=[batched],closure=0,...} =
        make_batched_guards complete_regions ctxt control summary 40 [full] 2 4 [(68,5),(2,5)]
      val {proofs=[explicit],closure=explicit_cover,...} =
        make_closed_guards complete_regions ctxt control summary 40 [full] 2 4 [(68,5),(2,5)]
      val _ = if explicit_cover > 0 then () else error "Explicit CRT cover did not check closure"
      val _ = Thm.match (Thm.cprop_of batched,Thm.cprop_of explicit)
      val _ = Thm.match (Thm.cprop_of explicit,Thm.cprop_of batched)
      val one = make_guarded ctxt control summary 100000 full 2 4 [(68,5),(2,5)]
      val many = make_guards ctxt control summary 100000 [full,full] 2 4 [(68,5),(2,5)]
      val _ = if #issued many = #issued one andalso #receiving many = #receiving one
          andalso #reused many > 0 andalso length (#proofs many) = 2 then ()
        else error "CRT repeated guard did not reuse its complete checked proof"
      val left_box = [15,7,1,2047]
      val right_box = [15,7,126,2047]
      val left = make_guarded ctxt control summary 100000 left_box 2 4 [(68,5),(2,5)]
      val right = make_guarded ctxt control summary 100000 right_box 2 4 [(68,5),(2,5)]
      val pair = make_guards ctxt control summary 100000 [left_box,right_box] 2 4 [(68,5),(2,5)]
      val _ = (case #proofs pair of [a,b] =>
          if Thm.prop_of a aconv Thm.prop_of (#proof left) andalso
              Thm.prop_of b aconv Thm.prop_of (#proof right) andalso
              #issued pair + #receiving pair <=
                #issued left + #receiving left + #issued right + #receiving right then ()
          else error "CRT multi-guard proof changed a guarded obligation"
        | _ => error "CRT multi-guard proof omitted a guard")
      val _ = (case Exn.capture (fn () =>
          make_guards ctxt control summary 100000 [full,[0,7,127,2047]] 2 4 [(68,5),(2,5)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT recurrence accepted an empty later guard")
      val _ = (case Exn.capture (fn () =>
          make_guards ctxt control summary 100000 [full,full] 2 4 [(68,5),(2,6)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT recurrence reused a foreign receiving label")
      val _ = (case Exn.capture (fn () =>
          make_guards ctxt control summary 1 [full,full] 2 4 [(68,5),(2,5)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT recurrence did not enforce its shared work limit")
      val (compact_control,control_ctxt) = materialize_in true ctxt 3 decisions
      val (compact_summary,compact_ctxt) = materialize_in true control_ctxt responses_limit responses
      fun compact roots = make compact_ctxt compact_control compact_summary 2 4 roots
      val {proof=named,...} = compact [(68,5),(2,5)]
      val exported = Assumption.export compact_ctxt ctxt named
      val _ = if Thm.prop_of proof aconv Thm.prop_of exported andalso null (Thm.hyps_of exported)
        then () else error "Compact CRT readers changed the exported recurrence"
      val _ = (case Exn.capture compact [(68,5),(2,6)] of
          Exn.Exn (ERROR _) => ()
        | _ => error "Compact CRT readers accepted a changed receiving fork")
      val _ = if issued <= 7 then () else error "Guarded recurrence rebuilt a discharged state"
      val _ = if receiving_reused > 0 then ()
        else error "An ordered receiver was proved again after its relevant axes closed"
      val _ = (case Exn.capture (fn () => make ctxt control summary 2 4 [(68,5),(2,6)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT synchronized wrap changed the receiving fork")
      val zero_control = materialize ctxt 3
        [Items [String "cross",Number 0],Items [String "cross",Number 10],
         decision 2 [(1,0),(126,1)]]
      val {proof=zero_dispatch,...} = make ctxt zero_control summary 2 4 [(0,5),(10,5)]
      val _ = (case Exn.capture (fn () =>
          make ctxt zero_control summary 2 4 [(0,5),(10,6)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT zero/ten dispatch lost its receiving fork")
      val _ = (case Exn.capture (fn () =>
          make ctxt zero_control summary 2 4 [(0,6),(10,5)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT zero/ten dispatch reused a different label binding")
      val _ = (case Exn.capture (fn () =>
          make ctxt zero_control summary 2 4 [(0,5),(0,6),(10,5)]) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT receiver association accepted a duplicate label")
      val stop = materialize ctxt 1 [Items [String "stop",Number 0]]
      val zero = materialize ctxt 1 [Items [String "summary",Number 0,Number 0]]
      val _ = (case Exn.capture (fn () => make_guarded ctxt stop zero 1 full 0 0 []) () of
          Exn.Exn (ERROR "CRT recurrence exceeds its control and receiving obligation budget") => ()
        | _ => error "CRT recurrence did not charge its receiving comparison")
      val {proof=stop_proof,...} = make ctxt stop zero 0 0 []
      val _ = writeln ("CRT synchronized compact obligations=" ^ Int.toString issued)
    in [exported,zero_dispatch,stop_proof,#proof edge_first,#proof edge_second] end
end
