(* Research receipt smoke. The receipt proposals are never executed as ML. *)
local
  open Comma_CRT_Proposals

  fun bounded_xml bytes path =
    let
      val input = File_Stream.open_input (Bytes.read_stream (bytes+1)) path
      val _ = if Bytes.size input <= bytes then () else error "CRT file budget exceeded"
    in XML.parse (Bytes.content input) end

  fun check_hint_shapes entry_target representative_targets path =
    let
      val dir = Path.explode path
      val limits = {xml_nodes=50000,xml_chars=500000,xml_depth=16,
        nodes=2000,edges=10000,roots=1000}
      fun load basename demand =
        let
          val body = bounded_xml 500000 (Path.append dir (Path.basic basename))
          val decoded = Comma_CRT_Cofactor_Hints.document limits demand body
        in writeln (basename ^ " contains " ^ Int.toString (Inttab.size (#nodes decoded)) ^
          " typed proof hints") end
      val _ = load "entry.xml" (Comma_CRT_Cofactor_Hints.Entries entry_target)
    in load "summary.xml" (Comma_CRT_Cofactor_Hints.Summaries representative_targets) end

  fun checked_cross ctxt control summary =
    let
      fun root ({roots,...}: proposal) offset =
        (case AList.lookup (op =) roots offset of SOME selected => selected
          | NONE => error "CRT recurrence is missing a demanded root")
      val mask = [1,2,4,768]
      val old_read = root control 0
      val next_offset = 79
      val expected = @{term Comma_Summary_Cross} $ nat next_offset
      val control_nodes = #nodes (control: proposal)
      val clock = Free ("crt_clock",clockT)
      fun selected (current: node) =
        (case #shape current of
          Literal actual => if actual aconv expected then []
            else error "CRT fixture crossed to a different receiving chart"
        | Decision (axis,links) =>
            let
              val lane = nth mask axis
              val (_,child) = the (find_first (fn (bits,_) =>
                Comma_CRT_Summary_Compare.overlap lane bits = lane) links)
              val edge = Comma_CRT_Guarded_Cofactor.selected_edge ctxt control_nodes mask (#id current) child
            in edge :: selected (get control_nodes child) end)
      val path = selected old_read
      val query = @{term comma_crt_box} $ Comma_CRT_Guarded_Cofactor.guard mask
      val condition = HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,query))
      val cross = HOLogic.mk_Trueprop (HOLogic.mk_eq
        (Thm.term_of (#read old_read) $ clock,
         @{term "Some :: comma_summary_control \<Rightarrow> comma_summary_control option"} $ expected))
      val control_proof = Goal.prove ctxt ["crt_clock"] [condition] cross
        (fn {context,prems} =>
          simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simps
            (map (fn edge => edge OF prems) path)) 1)
      val arena = #nodes (summary: proposal)
      val compared = Comma_CRT_Summary_Compare.under_guard ctxt mask
        {arena=arena,id= #id (root summary 0),receiving=false}
        {arena=arena,id= #id (root summary next_offset),receiving=true}
      val view = @{term comma_crt_summary_step_view} $
        Thm.term_of (#read old_read) $ Thm.term_of (#read (root summary 0)) $ nat next_offset $
        Thm.term_of (#read (root summary next_offset)) $ clock
      val step = Goal.prove ctxt ["crt_clock"] [condition] (HOLogic.mk_Trueprop view)
        (fn {context,prems} =>
          let val source_offsets = context |> Simplifier.add_simps
              @{thms comma_offset_representatives_def list.set}
          in resolve_tac context @{thms comma_crt_summary_step_view_cross} 1 THEN
            resolve_tac context [control_proof OF prems] 1 THEN
            simp_tac source_offsets 1 THEN
            resolve_tac context [#proof compared OF prems] 1 end)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "guarded CRT fixture crossing and its exact successor summary" [step]
    in writeln ("CRT receiving comparisons issued=" ^ Int.toString (#issued compared) ^
      ", reused=" ^ Int.toString (#reused compared)) end

  fun checked_entry ctxt ({nodes,...}: proposal) bindings =
    let
      open Comma_CRT_Source_Charts
      val source = Entry (4,0,2)
      val source_term = chart_term source
      fun binding chart =
        (case Termtab.lookup bindings (chart_term chart) of SOME found => found
          | NONE => error "Missing demanded Entry or Near chart")
      val {action,observation,equations,...} = binding source
      val (displacement,arms) = (case action of Entry_Action issued => issued
        | _ => error "CRT selector was issued from the wrong chart")
      val residue = 100
      val successor = (case AList.lookup (op =) arms residue of SOME chart => chart
        | NONE => error "The proved residue has no receiving chart")
      val headroom = (case successor of Near (4,0,h) => h
        | _ => error "A selected CRT Entry arm left the source sector")
      val masks = [5,7,127,2047]
      val guard_read = Comma_CRT_Entry_Guard.issue ctxt (Comma_CRT_Entry_Guard.prepare ctxt) displacement 2 masks residue
      val successor_node = #observation (binding successor)
      val observed = Comma_CRT_Summary_Compare.same_clock ctxt masks
        {arena=nodes,id= #id observation,receiving=false}
        {arena=nodes,id= #id successor_node,receiving=false}
      val phase = Free ("crt_phase",@{typ nat})
      val clock = @{term comma_summary_clock_of} $
        Envir.beta_norm (@{term "\<lambda>r::nat. r mod 924"} $ phase)
      val rectangle = Comma_CRT_Guarded_Cofactor.guard masks
      val predicate = @{term comma_crt_box} $ rectangle
      val incoming = HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,predicate))
      val readout = @{term comma_summary_chart_control} $ phase
      val conclusion = HOLogic.mk_Trueprop (HOLogic.mk_eq
        (readout $ source_term,readout $ chart_term successor))
      val bind = [("r",phase),("masks",rectangle),("P",nat displacement),("f",nat 4),
        ("d",nat 0),("x",nat 2),("h",nat headroom),("residue",nat residue)]
      val rule = Drule.infer_instantiate ctxt
        (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bind)
        @{thm comma_crt_source_entry_box}
      val exact_entry = Goal.prove ctxt ["crt_phase"] [incoming] conclusion
        (fn {context,prems} =>
          let
            val arithmetic = Comma_Entry_Arithmetic.signed_context context
              |> Simplifier.add_simps (@{thms comma_finite_guard_extra_def} @ equations)
          in
            resolve_tac context [rule] 1 THEN
            resolve_tac context prems 1 THEN
            resolve_tac context [guard_read] 1 THEN
            ALLGOALS (simp_tac arithmetic)
          end)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "source-owned CRT Entry action and ordered receiving readout" [exact_entry,#proof observed]
    in writeln ("CRT source Entry comparisons issued=" ^ Int.toString (#issued observed) ^
      ", reused=" ^ Int.toString (#reused observed)) end


  fun check_receipts path =
    let
      val directory = Path.explode path
      fun load basename sort =
        let
          val tree = bounded_xml 5000000 (Path.append directory (Path.basic basename))
          val proposal = document @{context} 100000 sort tree
          val _ = writeln (basename ^ ": typed nodes=" ^ Int.toString (Inttab.size (#nodes proposal)))
        in proposal end
      val control = load "control.xml" Control
      val started = Time.now ()
      val source = Comma_CRT_Source_Charts.load @{context} control
      val equations = maps (#equations o snd) (Termtab.dest source)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
        "local CRT source chart equations" equations
      val _ = writeln ("Checked " ^ Int.toString (length equations) ^
        " source chart bindings in " ^ Time.toString (Time.- (Time.now (), started)) ^ "s")
      val links = Comma_CRT_Source_Charts.link_local @{context} control source
      val prepared = Comma_CRT_Entry_Guard.prepare @{context}
      val selectors = Comma_CRT_Full_Selector.catalogue @{context} prepared (#nodes control) source
      val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
        "source-owned local residue selectors" (map #proof selectors)
      val _ = writeln ("CRT source selector catalogue: displacements=" ^
        Int.toString (length selectors) ^ ", proved cofactors=" ^
        Int.toString (fold (fn row => fn total => #leaves row + total) selectors 0))
      val _ = checked_entry @{context} control source
      val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
        "ordered CRT chart links" links
      val _ = writeln ("Checked " ^ Int.toString (length links) ^ " ordered CRT chart links")
      val summary = load "summary.xml" Summary
      val _ = checked_cross @{context} control summary
      fun entry (Items [String "entry",Items [String "entry",Number f,Number d,Number x],
                       Number _,Number _,Number _,Items _]) = SOME (f,d,x)
        | entry _ = NONE
      val _ = (case getenv "COMMA_CRT_HINTS" of "" => ()
        | path => check_hint_shapes (map_filter entry (#bindings control))
            (map fst (#roots control)) path)

      val node = (case AList.lookup (op =) (#roots summary) 0 of
        SOME selected => selected
        | NONE => error "CRT proposal has no representative zero")
      val read = Thm.term_of (#read node)
      fun at r height =
        let
          val clock = @{term comma_summary_clock_of} $ nat r
          val response = @{term "Some :: (nat \<times> comma_decade_terminal) \<Rightarrow> (nat \<times> comma_decade_terminal) option"} $
            HOLogic.mk_prod (nat height, @{term Comma_Terminal_Landmine})
          val equation = HOLogic.mk_Trueprop (HOLogic.mk_eq (read $ clock, response))
        in
          Goal.prove @{context} [] [] equation
            (fn {context,...} => simp_tac
              (context |> Simplifier.add_simps
                @{thms comma_crt_choose.simps comma_crt_axis_def comma_summary_clock_of_def})
              1)
        end
      val results = [at 57 5, at 77 2]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
        "CRT proposal phase separation smoke" results
    in writeln ("CRT proposal phase separation checked, charts=" ^ Int.toString (length (#bindings control))) end
in
  val template = materialize @{context} 1 [Items [String "stop", Number 0]]
  fun single_near increment: proposal =
    {roots=[], nodes=template,
      bindings=[Items [String "near", Items [String "near", Number 1, Number 0, Number 2],
        Number 0, Number increment,
        Items [String "next", Items [String "entry", Number 2, Number 0, Number 80]]]]}
  val local_equations = Comma_CRT_Source_Charts.load @{context} (single_near 82)
  val equations = maps (#equations o snd) (Termtab.dest local_equations)
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "literal increment and elapsed weight" equations
  val _ = (case Exn.capture (Comma_CRT_Source_Charts.load @{context}) (single_near 1) of
    Exn.Exn (ERROR _) => ()
    | _ => error "CRT source check mistook elapsed weight for the literal increment")
  fun literal_view receiving =
    let
      val clock = @{term "(0,0,0,0) :: comma_summary_clock"}
      val control = @{term "\<lambda>_::comma_summary_clock. Some (Comma_Summary_Cross 68)"}
      val current = @{term "\<lambda>_::comma_summary_clock. Some (2::nat,Comma_Terminal_Fork 4)"}
      val goal = @{term comma_crt_summary_step_view} $ control $ current $ nat 68 $ receiving $ clock
    in Goal.prove @{context} [] [] (HOLogic.mk_Trueprop goal)
      (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps
        @{thms comma_crt_summary_step_view_def comma_offset_representatives_def list.set})) 1) end
  val stop = Goal.prove @{context} [] []
    @{prop "comma_crt_summary_step_view (\<lambda>_. Some (Comma_Summary_Stop Comma_Terminal_Landmine))
      (\<lambda>_. Some (0,Comma_Terminal_Landmine)) 68 (\<lambda>_. None) (0,0,0,0)"}
    (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps
      @{thms comma_crt_summary_step_view_def})) 1)
  val cross = literal_view @{term "\<lambda>_::comma_summary_clock. Some (1::nat,Comma_Terminal_Fork 4)"}
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "independent CRT stop and cross terminal controls" [stop,cross]
  val _ = (case Exn.capture literal_view @{term "\<lambda>_::comma_summary_clock. Some (1::nat,Comma_Terminal_Fork 5)"} of
      Exn.Exn (ERROR _) => ()
    | _ => error "CRT crossing accepted a changed receiving fork")
  val mutated_selector = materialize @{context} 3
    [Items [String "residue",Number 100],Items [String "residue",Number 120],
      Items [String "branch",Number 0,Items
        [Items [Number 5,Number 1],Items [Number 10,Number 0]]]]
  val _ = (case Exn.capture (fn () =>
      Comma_CRT_Full_Selector.issue @{context}
        (Comma_CRT_Entry_Guard.prepare @{context}) mutated_selector 220 2 2) () of
        Exn.Exn (ERROR _) => ()
      | _ => error "CRT source selector accepted swapped parity outputs")
  val _ = (case getenv "COMMA_CRT_PROPOSAL" of "" => ()
    | path => check_receipts path)
end
