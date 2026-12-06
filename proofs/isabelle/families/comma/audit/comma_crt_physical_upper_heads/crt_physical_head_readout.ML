(* Bind a checked chart receipt to its declared physical boundary reader. *)
structure Comma_CRT_Physical_Head_Readout =
struct
  open Comma_CRT_Proposals
  structure Source = Comma_CRT_Source_Read
  structure Charts = Comma_CRT_Source_Charts
  structure Boundary = Comma_CRT_Source_Partition
  structure Head = Comma_CRT_Boundary_Head_Adapter
  structure Receipts = Comma_CRT_Physical_Source_Closure.Sector_Receipts

  fun issue ctxt requests =
    let
      val thy = Proof_Context.theory_of ctxt
      val {graph,heads} = Comma_CRT_Future_Head_Registry.require thy
      val receipts = Receipts.get thy
      val phase = Free ("crt_phase",@{typ nat})
      val clock = @{term comma_summary_clock_of} $
        HOLogic.mk_binop @{const_name modulo} (phase,nat 924)
      fun one (side,digit) =
        let
          val head = (case find_first (fn ({side=kind,digit=d,...}: Head.head) =>
              kind = side andalso d = digit) heads of SOME value => value
            | NONE => error "Unknown CRT physical head")
          val (kind,chart) = (case side of
              Boundary.North => (@{term Comma_N},Charts.Near (digit-1,0,1))
            | Boundary.Zero => (@{term Comma_Z},Charts.Entry (digit,0,0)))
          val chart_term = Charts.chart_term chart
          val proof = (case Termtab.lookup receipts chart_term of SOME value => value
            | NONE => error "Physical head lacks its checked source chart")
          val guarded = Source.at_phase ctxt phase proof
          val premise = (case Thm.prems_of guarded of [value] => value
            | _ => error "Physical head does not have its complete clock guard")
          val admitted = Goal.prove ctxt ["crt_phase"] [] premise
            (fn {context,...} => SOLVED' (simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simps
              @{thms comma_crt_full_box_admitted comma_summary_clock_of_admitted})) 1)
          val checked = guarded OF [admitted]
          val boundary = HOLogic.mk_prod (kind,HOLogic.mk_prod (nat digit,phase))
          val source = @{term comma_finite_initial} $ boundary
          val initial = Goal.prove ctxt ["crt_phase"] [] (Source.equality source chart_term)
            (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps
              @{thms comma_finite_initial_def})) 1)
          val decoded = Source.at_phase ctxt phase initial
          val projection = @{term comma_crt_chart_projection} $ phase $
            (@{term comma_summary_chart_control} $ phase $ source)
          val reader = Thm.term_of (#read (get graph (#control head))) $ clock
          val target = Source.equality reader
            (@{term "Some :: comma_summary_control \<Rightarrow> comma_summary_control option"} $ projection)
        in Goal.prove ctxt ["crt_phase"] [] target (fn {context,...} =>
          SOLVED' (simp_tac (put_simpset HOL_basic_ss context |>
            Simplifier.add_simps [decoded,checked])) 1)
        end
    in map one requests end
end
