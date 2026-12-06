(* Consume source and recurrence receipts from one guarded CRT batch as a
   source-closed semantic-summary region. *)
structure Comma_CRT_Summary_Region_Consumer =
struct
  open Comma_CRT_Proposals
  structure Batch = Comma_CRT_Guard_Batch
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Region = Comma_CRT_Guard_Union
  structure Replay = Comma_CRT_Synchronized_Replay
  structure Fixture = Comma_CRT_Published_Reader_Smoke

  fun report root stage work =
    Comma_Proof_Profile.semantic_scope "Comma_CRT_Summary_Region_Consumption"
      "summary-receipt" root NONE stage (fn _ => work ())

  val normalize_theorem = Conv.fconv_rule Drule.beta_eta_conversion

  val clockT = @{typ comma_summary_clock}
  val offsetT = @{typ nat}
  val controlT = @{typ comma_summary_control}
  val summaryT = @{typ "nat \<times> comma_decade_terminal"}
  val invalid = @{term Comma_Summary_Invalid}
  val default_summary = HOLogic.mk_prod (nat 0, @{term "Comma_Terminal_Fork 4"})

  fun read graph id = Thm.term_of (#read (get graph id))

  fun none T = Const (@{const_name None}, Type (@{type_name option}, [T]))

  fun defaulted d option =
    let val T = fastype_of d
    in Const (@{const_name case_option}, T --> (T --> T) --> fastype_of option --> T) $
      d $ Const (@{const_name id},T --> T) $ option end

  fun select target offset value otherwise =
    Const (@{const_name If}, HOLogic.boolT --> fastype_of value -->
      fastype_of value --> fastype_of value) $
      HOLogic.mk_eq (target, nat offset) $ value $ otherwise

  fun indexed_reads T node graph roots =
    let
      val target = Free ("crt_target_offset", offsetT)
      val fallback = Abs ("clock",clockT,none T)
      fun entry (root: Batch.root) tail =
        select target (#offset root) (read graph (node root)) tail
    in Term.lambda target (fold_rev entry roots fallback) end

  val scope_simps = @{thms comma_crt_receiving_scope_equations}

  fun semantic_region scope =
    let
      val c = Free ("crt_region_clock", clockT)
      val x = Free ("crt_region_offset", offsetT)
    in Term.lambda c (Term.lambda x (HOLogic.mk_mem (c, scope $ x))) end

  fun source_slice (root: Batch.root) clock_set =
    let
      val c = Free ("crt_slice_clock", clockT)
      val x = Free ("crt_slice_offset", offsetT)
      val selected = HOLogic.mk_eq (x, nat (#offset root))
      val inside = HOLogic.mk_mem (c, clock_set)
    in Term.lambda c (Term.lambda x (HOLogic.mk_conj (selected,inside))) end

  fun definitions graph =
    Inttab.dest graph
    |> map_filter (fn (_,node: node) => Option.map Lazy.force (#definition node))

  fun simp_rules control_graph summary_graph =
    definitions control_graph @ definitions summary_graph @ scope_simps @
      @{thms comma_crt_choose.simps comma_crt_axis_def comma_crt_box_def
        comma_summary_clock_of_def
        comma_summary_clock_next_def comma_summary_clock_next_exact
        comma_project_summary_control.simps
        if_True if_False list.set insert_iff empty_iff nth_Cons' Let_def
        option.simps fst_conv snd_conv simp_thms}

  type readers = {control: term, summary: term, controls: term, summaries: term,
    region: term, scope: term}
  type checked_root = {offset: int, slice: term, checked: thm}

  fun functions control_graph summary_graph roots: readers =
    let
      val c = Free ("crt_semantic_clock", clockT)
      val x = Free ("crt_semantic_offset", offsetT)
      val (scope,_) = Replay.prepare_regions
        (map (fn ({offset,guards,...}: Batch.root) => (offset,guards)) roots)
      val control_options = indexed_reads controlT #control control_graph roots
      val summary_options = indexed_reads summaryT #summary summary_graph roots
      val control = Term.lambda c (Term.lambda x
        (defaulted invalid (control_options $ x $ c)))
      val summary = Term.lambda c (Term.lambda x
        (defaulted default_summary (summary_options $ x $ c)))
    in {control=control,summary=summary,
      controls=control_options, summaries=summary_options,
      region=semantic_region scope, scope=scope} end

  fun prove_slice ctxt rules ({control,summary,controls,summaries,region,scope}: readers)
    covered roots root guard source recurrence =
    let
      val slice = source_slice root (@{term comma_crt_box} $ Cofactor.guard guard)
      val goal = HOLogic.mk_Trueprop
        (@{term comma_crt_summary_slice_checked} $ slice $ region $ control $ summary)
      val checked = Goal.prove ctxt [] [] goal (fn {context,...} =>
        let
          fun bound_source {context,params,prems,...} =
            let
              val phase = snd (hd params)
              val smaller = hd prems
              val slice = nth prems 2
              val offset = slice RS @{thm conjunct1}
              val inside = slice RS @{thm conjunct2}
              val reduced = @{thm mod_less} OF [smaller]
              val source_at = Drule.infer_instantiate context [(("crt_phase",0),phase)] source
              val normalize = put_simpset HOL_basic_ss context |> Simplifier.add_simp reduced
              val witnessed = Simplifier.full_simplify normalize source_at OF [inside]
              val selected = normalize |> Simplifier.add_simps
                (@{thms if_True if_False numeral_eq_iff numeral_neq_zero
                  zero_neq_numeral num.simps option.case id_apply simp_thms} @ [offset])
              val option = Free ("read_control",Type (@{type_name option},[controlT]))
              val decode = Term.lambda option (defaulted invalid option)
              val bridge = Drule.infer_instantiate context [(("f",0),Thm.cterm_of context decode)]
                @{thm arg_cong}
              val answer = Simplifier.full_simplify selected (bridge OF [witnessed])
              fun finish state =
                (case Seq.pull (resolve_tac context [answer] 1 state) of
                  SOME (result,rest) => Seq.cons result rest
                | NONE => error ("CRT source receipt does not match its decoded readout: " ^
                    Thm.string_of_thm context answer ^ "\nExpected: " ^
                    Syntax.string_of_term context (Thm.term_of (Thm.cprem_of state 1))))
            in simp_tac selected 1 THEN finish end
          fun select_row {context,params,prems,...} =
            let
              val clock = snd (hd params)
              val offset = nth prems 2 RS @{thm conjunct1}
              val inside = nth prems 2 RS @{thm conjunct2}
              val facts = Drule.infer_instantiate context [(("crt_clock",0),clock)] recurrence OF [inside]
              val view = facts RS @{thm conjunct1}
              val closed = facts RS @{thm conjunct2}
              val bindings = [("controls",controls),("summaries",summaries),("scope",scope),
                ("fallback",default_summary)]
              val rule = Drule.infer_instantiate context
                (map (fn (name,value) => ((name,0),Thm.cterm_of context value)) bindings)
                @{thm comma_crt_slice_row_from_view}
              val selected = put_simpset HOL_basic_ss context |> Simplifier.add_simps
                (@{thms if_True if_False numeral_eq_iff numeral_neq_zero
                  zero_neq_numeral num.simps option.case id_apply simp_thms} @ [offset])
              val current_view = Simplifier.full_simplify selected view
              val current_closed = Simplifier.full_simplify selected closed
              val next_clock = @{term comma_summary_clock_next} $ Thm.term_of clock
              val admitted = Drule.infer_instantiate context [(("c",0),clock)]
                @{thm comma_crt_next_clock_admitted}
              fun presence ({summary,...}: Batch.root) =
                Drule.infer_instantiate context
                  [(("crt_clock",0),Thm.cterm_of context next_clock)] (covered summary) OF [admitted]
              val receive = selected |> Simplifier.add_simps
                (scope_simps @ @{thms empty_iff} @ map presence roots)
                |> Splitter.add_split @{thm if_split_asm}
              fun step label work state =
                (case Seq.pull (work state) of
                  SOME (result,rest) => Seq.cons result rest
                | NONE => error ("CRT selected receiver " ^ label ^ ": " ^
                    Syntax.string_of_term context (Thm.term_of (Thm.cprem_of state 1))))
            in step "row rule" (resolve_tac context [rule] 1) THEN
              step "indexed view" (SOLVED' (simp_tac (selected |> Simplifier.add_simp current_view)) 1) THEN
              step "closure guard" (SOLVED' (simp_tac (selected |> Simplifier.add_simp current_closed)) 1) THEN
              step "payload presence" (SOLVED' (SELECT_GOAL (auto_tac receive)) 1)
            end
          fun close_region {context,params,prems,...} =
            let
              val clock = snd (hd params)
              val offset = nth prems 2 RS @{thm conjunct1}
              val inside = nth prems 2 RS @{thm conjunct2}
              val facts = Drule.infer_instantiate context [(("crt_clock",0),clock)] recurrence OF [inside]
              val closed = facts RS @{thm conjunct2}
              val selected = put_simpset HOL_basic_ss context |> Simplifier.add_simps
                (@{thms if_True if_False numeral_eq_iff numeral_neq_zero
                  zero_neq_numeral num.simps option.case id_apply simp_thms} @ [offset])
              val (_,args) = strip_comb (HOLogic.dest_Trueprop (Thm.concl_of closed))
              val reader = hd args
              val rule = Drule.infer_instantiate context
                [(("read",0),Thm.cterm_of context reader),(("scope",0),Thm.cterm_of context scope),
                  (("c",0),clock),(("y",0),snd (nth params 2))]
                @{thm comma_crt_closed_reader_transport}
              val transition = rule OF [closed]
              val demanded = Thm.term_of (Thm.cprem_of transition 1)
              val identified = Simplifier.full_simplify selected (nth prems 3)
              val bound_cross = Goal.prove context [] [] demanded (fn {context,...} =>
                if Thm.concl_of identified aconv @{prop False}
                then resolve_tac context [@{thm FalseE} OF [identified]] 1
                else SOLVED' (simp_tac (selected |> Simplifier.add_simp identified)) 1)
            in resolve_tac context [transition OF [bound_cross]] 1 end
          fun require stage step state =
            (case Seq.pull (step state) of
              SOME (result,rest) => Seq.cons result rest
            | NONE => error ("CRT slice " ^ Int.toString (#offset root) ^ " failed at " ^ stage ^
                ": " ^ Syntax.string_of_term context (Thm.term_of (Thm.cprem_of state 1))))
        in
          resolve_tac context [@{thm comma_crt_summary_sliceI}] 1 THEN
          require "physical source" (Subgoal.FOCUS bound_source context 1) THEN
          require "ordered recurrence" (Subgoal.FOCUS select_row context 1) THEN
          require "receiving closure" (Subgoal.FOCUS close_region context 1)
        end)
    in (slice,checked) end

  fun compose_slices ctxt ({control,summary,region,scope,...}: readers) root enclosing checked_slices =
    let
      val (composition, target) = (case enclosing of
          NONE => (@{thm comma_crt_summary_region_from_slices}, [])
        | SOME slice => (@{thm comma_crt_summary_slice_from_slices}, [("slice",slice)]))
      val slices = map #1 checked_slices
      val checks = map #2 checked_slices
      val sliceT = fastype_of (hd slices)
      val slices_list = HOLogic.mk_list sliceT slices
      val rule = Drule.infer_instantiate ctxt
        (map (fn (name,t) => ((name,0),Thm.cterm_of ctxt t))
          ([("slices",slices_list),("region",region),("control",control),("summary",summary)] @ target))
        composition |> normalize_theorem
      val cover_prop = Thm.term_of (Thm.cprem_of rule 1)
      val family_prop = Thm.term_of (Thm.cprem_of rule 2)
      val cover = report root "slice-cover" (fn () =>
        Goal.prove ctxt [] [] cover_prop (fn {context,...} =>
          let
            val unions = put_simpset HOL_ss context |> Simplifier.add_simps
              @{thms list.set image_insert image_empty Union_insert Union_empty
                Un_iff insert_iff empty_iff Bex_def prod.inject simp_thms}
              |> Splitter.add_split @{thm if_split_asm}
            fun indexed () =
              let
                val entries = snd (Term.dest_comb scope)
                val rule = Drule.infer_instantiate context
                  [(("entries",0),Thm.cterm_of context entries)]
                  @{thm comma_crt_receiving_scope_slice_cover}
                val expand = put_simpset HOL_basic_ss context |>
                  Simplifier.add_simps @{thms list.map prod.case}
                val bound = Simplifier.full_simplify expand rule |> normalize_theorem
              in resolve_tac context [bound] 1 THEN assume_tac context 1 end
          in if is_some root then auto_tac unions else indexed () end))
      val s = Free ("slice",sliceT)
      val slice_check = @{term comma_crt_summary_slice_checked} $ s $ region $ control $ summary
      val all_slices = HOLogic.mk_Trueprop
        (Const (@{const_name list_all},(sliceT --> HOLogic.boolT) -->
          HOLogic.listT sliceT --> HOLogic.boolT) $ Term.lambda s slice_check $ slices_list)
      val family = report root "slice-family" (fn () =>
        let
          val all = Goal.prove ctxt [] [] all_slices (fn {context,...} =>
            let
              val expand = put_simpset HOL_basic_ss context |> Simplifier.add_simps
                @{thms list_all_Nil_iff list_all_Cons_iff}
              fun finish [] = resolve_tac context @{thms TrueI} 1
                | finish (proof::rest) =
                    resolve_tac context @{thms conjI} 1 THEN
                    resolve_tac context [proof] 1 THEN finish rest
            in simp_tac expand 1 THEN finish checks end)
          val member = (@{thm list_all_iff[THEN iffD1]} OF [all]) RS @{thm bspec}
        in Goal.prove ctxt [] [] family_prop (fn {context,...} =>
          resolve_tac context [member] 1 THEN assume_tac context 1) end)
      fun bind expected proof =
        let
          val variables = Term.add_vars (Thm.prop_of proof) []
          fun abstract (name,T) theorem =
            (case filter (fn ((variable,_),typ) => variable = name andalso typ = T) variables of
              [variable] => Thm.forall_intr (Thm.cterm_of ctxt (Var variable)) theorem
            | _ => error ("CRT regional receipt has no unique binder for " ^ name))
          val closed = if Thm.prop_of proof aconv expected then proof
            else fold_rev abstract (Logic.strip_params expected) proof
          val exact = normalize_theorem closed
          val _ = if Thm.prop_of exact aconv expected then ()
            else error "CRT regional receipt has a different quantified scope"
        in exact end
    in report root "slice-composition" (fn () =>
      Thm.implies_elim (Thm.implies_elim rule (bind cover_prop cover)) (bind family_prop family)) end

  fun prove_source_state ctxt rules region state =
    let
      val goal = HOLogic.mk_Trueprop
        (@{term comma_crt_summary_state_region} $ region $ state)
    in Goal.prove ctxt [] [] goal (fn {context,...} =>
      let val context' = context |> Simplifier.add_simps rules
        |> Simplifier.add_simps @{thms comma_crt_summary_state_region_def
          comma_decade_admitted.simps comma_offset_representative_def
          comma_offset_orbit_def comma_digit_orbit_sum_def power2_eq_square
          zmod_zminus1_eq_if zmod_zminus2_eq_if
          comma_offset_representatives_def nth_Cons' list.set
          comma_summary_clock_of_def comma_crt_box_def simp_thms}
      in simp_tac context' 1 THEN auto_tac context' end) end

  fun prove_exact_summary ctxt rules region_checked state height terminal region control summary =
    let
      val source = prove_source_state ctxt rules region state
      val rule = Drule.infer_instantiate ctxt
        (map (fn (name,t) => ((name,0),Thm.cterm_of ctxt t))
          [("region",region),("control",control),("summary",summary),("s",state)])
        @{thm comma_crt_graph_exact_summary_on_region} |> normalize_theorem
      val result = Thm.implies_elim (Thm.implies_elim rule (normalize_theorem region_checked))
        (normalize_theorem source)
      val goal = HOLogic.mk_Trueprop (@{term comma_decade_exact_summary} $ state $
        nat height $ terminal)
      val decode = ctxt |> Simplifier.add_simps (rules @
        @{thms comma_graph_summary_height_def comma_graph_summary_terminal_def
          comma_offset_representative_def comma_offset_representatives_def
          comma_offset_orbit_def comma_digit_orbit_sum_def power2_eq_square
          zmod_zminus1_eq_if zmod_zminus2_eq_if comma_summary_clock_of_def nth_Cons' simp_thms})
      val (_,readouts) = strip_comb (HOLogic.dest_Trueprop (Thm.concl_of result))
      fun readout actual expected =
        let val equality = HOLogic.mk_Trueprop (HOLogic.mk_eq (actual,expected))
        in Goal.prove ctxt [] [] equality (fn _ => SOLVED' (simp_tac decode) 1) end
      val height_eq = readout (nth readouts 1) (nat height)
      val terminal_eq = readout (nth readouts 2) terminal
      val publish = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps [height_eq,terminal_eq]
      val exact = Simplifier.full_simplify publish result
    in Goal.prove ctxt [] [] goal (fn {context,...} => resolve_tac context [exact] 1) end

  fun prepare ctxt control_graph summary_graph (roots: Batch.root list) =
    let
      fun index (root: Batch.root) known =
        if Inttab.defined known (#offset root) then error "CRT region repeats a declared root"
        else Inttab.update_new (#offset root, root) known
      val by_root = fold index roots Inttab.empty
      val _ = if null roots then error "CRT summary region has no declared roots" else ()
      val readers = functions control_graph summary_graph roots
      val rules = simp_rules control_graph summary_graph
      val covered = Comma_CRT_Reader_Coverage.make ctxt summary_graph (Inttab.size summary_graph)
      fun align ({offset,guards,source,recurrence,...}: Batch.receipt) =
        let
          val root = (case Inttab.lookup by_root offset of
              SOME root => root
            | NONE => error "CRT receipt names an undeclared source root")
          val _ = if #guards root = guards andalso not (null guards) andalso
              length guards = length source andalso length guards = length recurrence then ()
            else error "CRT region receipt does not match its declared source guard"
        in (root, guards ~~ (source ~~ recurrence)) end
      fun check (root: Batch.root, guards) =
        let
          val offset = #offset root
          val checked = report (SOME offset) "guarded-slices" (fn () =>
            map (fn (guard,(source,recurrence)) =>
              prove_slice ctxt rules readers covered roots root guard source recurrence) guards)
          val slice = source_slice root (Region.region (#guards root))
          val proof = compose_slices ctxt readers (SOME offset) (SOME slice) checked
        in {offset=offset,slice=slice,checked=proof}: checked_root end
      fun group (receipts: Batch.receipt list) =
        let
          val offsets = map #offset receipts
          val _ = if not (null offsets) andalso length (distinct (op =) offsets) = length offsets
            then () else error "CRT group needs distinct source receipts"
          val aligned = map align receipts
        in map check aligned end
      fun finish (checked: checked_root list) =
        let
          val _ = if sort int_ord (map #offset checked) = Inttab.keys by_root
            then () else error "CRT checked slices do not cover the declared roots"
          val by_offset = Inttab.make (map (fn (receipt: checked_root) => (#offset receipt,receipt)) checked)
          fun select (root: Batch.root) =
            let val {slice,checked,...} = the (Inttab.lookup by_offset (#offset root))
            in (slice,checked) end
        in compose_slices ctxt readers NONE NONE (map select roots) end
    in {group=group,finish=finish,readers=readers,rules=rules} end

  fun check lthy =
    let
      val ((control_graph,summary_graph),lthy2) = Fixture.publish lthy
      val ctxt = Local_Theory.target_of lthy2
      val roots = Fixture.roots @ Fixture.longer_region
      val request = Batch.prepare ctxt control_graph summary_graph roots
      val batches = map (request 250 40) [[68,90],[6],[20,58]]
      val receipts = maps #receipts batches
      val _ = if forall (fn batch => #source_used batch > 0 andalso #recurrence_used batch > 0) batches
          andalso map #offset receipts = [68,90,6,20,58] then ()
        else error "CRT region consumer lost a charged source or receiving batch"
      val {group,finish,readers={control,summary,region,...},rules} =
        prepare ctxt control_graph summary_graph roots
      val checked = maps (group o #receipts) batches
      val region_checked = finish checked
      val state68 = @{term Comma_Decade} $ nat 11 $ nat 68
      val state90 = @{term Comma_Decade} $ nat 12 $ nat 90
      val fork4 = @{term "Comma_Terminal_Fork 4"}
      val exact68 = report (SOME 68) "exact-summary" (fn () =>
        prove_exact_summary ctxt rules region_checked state68 1 fork4 region control summary)
      val exact90 = report (SOME 90) "exact-summary" (fn () =>
        prove_exact_summary ctxt rules region_checked state90 0 fork4 region control summary)
      val exact6 = report (SOME 6) "exact-summary" (fn () =>
        prove_exact_summary ctxt rules region_checked (@{term "Comma_Decade 374 6"}) 2
          (@{term Comma_Terminal_Landmine}) region control summary)
      fun refuse description work =
        (case Exn.capture work () of
          Exn.Exn (ERROR _) => ()
        | _ => error ("CRT summary accepted " ^ description))
      val _ = refuse "a missing checked source group" (fn () => finish (tl checked))
      val _ = refuse "a duplicate source receipt" (fn () => group (hd receipts :: receipts))
      val _ = refuse "a phase outside its declared source guard" (fn () =>
        prove_source_state ctxt rules region (@{term "Comma_Decade 11 90"}))
      val _ = refuse "a different ordered terminal" (fn () =>
        prove_exact_summary ctxt rules region_checked state68 1
          (@{term "Comma_Terminal_Fork 5"}) region control summary)
      val control_at = fn phase => fn offset =>
        control $ (@{term comma_summary_clock_of} $ nat phase) $ nat offset
      val summary_at = fn phase => fn offset =>
        summary $ (@{term comma_summary_clock_of} $ nat phase) $ nat offset
      fun response phase offset =
        HOLogic.mk_prod (control_at phase offset,summary_at phase offset)
      val responses_distinct = Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_not
          (HOLogic.mk_eq (response 11 68,response 12 90))))
        (fn {context,...} =>
          simp_tac (context |> Simplifier.add_simps
            (rules @ @{thms fst_conv snd_conv})) 1)
      val _ = if forall (fn proof => Thm.nprems_of proof = 0)
          [region_checked,exact68,exact90,exact6] then ()
        else error "CRT summary consumer retained open proof premises"
      val (_,lthy3) = Local_Theory.note
        ((Binding.name "comma_crt_region_example_summary_receipts",[]),[region_checked]) lthy2
      val (_,lthy4) = Local_Theory.note
        ((Binding.name "comma_crt_region_example_exact_summary",[]),[exact68,exact90,exact6]) lthy3
      val (_,lthy5) = Local_Theory.note
        ((Binding.name "comma_crt_region_example_responses_distinct",[]),[responses_distinct]) lthy4
    in
      lthy5
    end
end
