(* Research receipt smoke. The receipt proposals are never executed as ML. *)
local
  open Comma_CRT_Proposals

  fun check_receipts path =
    let
      val directory = Path.explode path
      fun load basename sort =
        let
          val tree = XML.parse (File.read (Path.append directory (Path.basic basename)))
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
      val summary = load "summary.xml" Summary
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
  val _ = (case getenv "COMMA_CRT_PROPOSAL" of "" => ()
    | path => check_receipts path)
end
