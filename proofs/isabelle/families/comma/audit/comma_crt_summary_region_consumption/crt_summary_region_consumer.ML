(* Consume source and recurrence receipts from one guarded CRT batch as a
   source-closed semantic-summary region. *)
structure Comma_CRT_Summary_Region_Consumer =
struct
  open Comma_CRT_Proposals
  structure Batch = Comma_CRT_Guard_Batch
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Region = Comma_CRT_Guard_Union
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

  fun receiving_scope roots =
    let
      val target = Free ("receiving_offset", offsetT)
      fun entry (root: Batch.root) tail =
        let val {offset,guards,...} = root
        in select target offset (Region.region guards) tail end
    in Term.lambda target (fold_rev entry roots (HOLogic.mk_set clockT [])) end

  fun semantic_region roots =
    let
      val c = Free ("crt_region_clock", clockT)
      val x = Free ("crt_region_offset", offsetT)
      val scope = receiving_scope roots
    in Term.lambda c (Term.lambda x (HOLogic.mk_mem (c, scope $ x))) end

  fun guard_slice (root: Batch.root) guard =
    let
      val c = Free ("crt_slice_clock", clockT)
      val x = Free ("crt_slice_offset", offsetT)
      val selected = HOLogic.mk_eq (x, nat (#offset root))
      val inside = HOLogic.mk_mem (c, @{term comma_crt_box} $ Cofactor.guard guard)
    in Term.lambda c (Term.lambda x (HOLogic.mk_conj (selected,inside))) end

  fun definitions graph =
    Inttab.dest graph
    |> map_filter (fn (_,node: node) => Option.map Lazy.force (#definition node))

  fun simp_rules control_graph summary_graph =
    definitions control_graph @ definitions summary_graph @
      @{thms comma_crt_choose.simps comma_crt_axis_def comma_crt_box_def
        comma_summary_clock_of_def
        comma_summary_clock_next_def comma_summary_clock_next_exact
        comma_project_summary_control.simps
        if_True if_False list.set insert_iff empty_iff nth_Cons' Let_def
        option.simps fst_conv snd_conv simp_thms}

  fun functions control_graph summary_graph roots =
    let
      val c = Free ("crt_semantic_clock", clockT)
      val x = Free ("crt_semantic_offset", offsetT)
      val control_options = indexed_reads controlT #control control_graph roots
      val summary_options = indexed_reads summaryT #summary summary_graph roots
      val control = Term.lambda c (Term.lambda x
        (defaulted invalid (control_options $ x $ c)))
      val summary = Term.lambda c (Term.lambda x
        (defaulted default_summary (summary_options $ x $ c)))
    in {control=control,summary=summary,
      controls=control_options, summaries=summary_options,
      region=semantic_region roots, scope=receiving_scope roots} end

  fun prove_slice ctxt control_graph summary_graph covered roots root guard source recurrence =
    let
      val {control,summary,controls,summaries,region,scope} =
        functions control_graph summary_graph roots
      val slice = guard_slice root guard
      val goal = HOLogic.mk_Trueprop
        (@{term comma_crt_summary_slice_checked} $ slice $ region $ control $ summary)
      val rules = simp_rules control_graph summary_graph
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
                (@{thms empty_iff} @ map presence roots)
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

  fun prove_region ctxt control_graph summary_graph roots checked_slices =
    let
      val {control,summary,region,...} = functions control_graph summary_graph roots
      val slices = map #1 checked_slices
      val checks = map #2 checked_slices
      val sliceT = fastype_of (hd slices)
      val slices_list = HOLogic.mk_list sliceT slices
      val rule = Drule.infer_instantiate ctxt
        (map (fn (name,t) => ((name,0),Thm.cterm_of ctxt t))
          [("slices",slices_list),("region",region),("control",control),("summary",summary)])
        @{thm comma_crt_summary_region_from_slices} |> normalize_theorem
      val cover_prop = Thm.term_of (Thm.cprem_of rule 1)
      val family_prop = Thm.term_of (Thm.cprem_of rule 2)
      val cover = report NONE "slice-cover" (fn () =>
        Goal.prove ctxt [] [] cover_prop (fn {context,...} =>
          let
            val unions = put_simpset HOL_ss context |> Simplifier.add_simps
              @{thms list.set image_insert image_empty Union_insert Union_empty
                Un_iff insert_iff empty_iff Bex_def simp_thms}
              |> Splitter.add_split @{thm if_split_asm}
          in auto_tac unions end))
      val s = Free ("slice",sliceT)
      val slice_check = @{term comma_crt_summary_slice_checked} $ s $ region $ control $ summary
      val all_slices = HOLogic.mk_Trueprop
        (Const (@{const_name list_all},(sliceT --> HOLogic.boolT) -->
          HOLogic.listT sliceT --> HOLogic.boolT) $ Term.lambda s slice_check $ slices_list)
      val family = report NONE "slice-family" (fn () =>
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
    in report NONE "region-composition" (fn () =>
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

  fun assemble ctxt control_graph summary_graph (roots: Batch.root list) receipts =
    let
      fun index (receipt as {offset,...}: Batch.receipt) known =
        if Inttab.defined known offset then error "CRT region repeats a source receipt"
        else Inttab.update_new (offset,receipt) known
      val by_root = fold index receipts Inttab.empty
      val _ = if not (null roots) andalso sort int_ord (map #offset roots) = Inttab.keys by_root
        then () else error "CRT region receipts do not cover the declared roots"
      fun align (root: Batch.root) =
        let
          val {guards,source,recurrence,...} = the (Inttab.lookup by_root (#offset root))
          val _ = if #guards root = guards andalso not (null guards) andalso
              length guards = length source andalso length guards = length recurrence then ()
            else error "CRT region receipt does not match its declared source guard"
        in (root, guards ~~ (source ~~ recurrence)) end
      val aligned = map align roots
      val covered = Comma_CRT_Reader_Coverage.make ctxt summary_graph (Inttab.size summary_graph)
      fun check (root: Batch.root, guards) =
        report (SOME (#offset root)) "guarded-slices" (fn () =>
          map (fn (guard,(source,recurrence)) =>
            prove_slice ctxt control_graph summary_graph covered roots root guard source recurrence) guards)
      val checked = maps check aligned
    in prove_region ctxt control_graph summary_graph roots checked end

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
      val region_checked = assemble ctxt control_graph summary_graph roots receipts
      val {control,summary,region,...} = functions control_graph summary_graph roots
      val rules = simp_rules control_graph summary_graph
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
      val _ = refuse "a missing source receipt" (fn () =>
        assemble ctxt control_graph summary_graph roots (tl receipts))
      val _ = refuse "a duplicate source receipt" (fn () =>
        assemble ctxt control_graph summary_graph roots (hd receipts :: receipts))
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
