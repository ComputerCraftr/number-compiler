structure Comma_Return_Check =
struct
  datatype boundary_receipt = Trace of thm | Semantic of thm
  (* The shared engine turns one admitted boundary into a checked macro and
     its complete ordered child list.  Both the selected return and local
     losing-branch certificates use this same arithmetic owner. *)
  fun make_engine ctxt =
    let
      val core = Comma_Fast_Kernel.make ctxt
      val (certify, certification) = Comma_Entry_Arithmetic.make_certifier ctxt
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms comma_boundary_valid_def comma_finite_initial_def
          comma_semantic_total_children_def comma_boundary_kind.case comma_boundary_kind.distinct
          comma_finite_outcome.case list.set insert_iff empty_iff
          comma_round_admitted.simps comma_round_delta.simps
          comma_shift_position.simps comma_return_shift_outcome.simps}
      fun nat n = HOLogic.mk_number @{typ nat} n
      fun prove proposition facts = certify (Goal.prove ctxt [] [] proposition
        (fn _ => simp_tac (arithmetic |> Simplifier.add_simps facts) 1))
      fun eq term = Simplifier.rewrite (#context core) (Thm.cterm_of ctxt term)
      fun number t = snd (HOLogic.dest_number t)
      fun canonical_natural t =
        (case try HOLogic.dest_number t of
          SOME (typ,n) => typ = @{typ nat} andalso n >= 0 andalso t aconv nat n
        | NONE => false)
      fun phase_of q = @{term "snd :: nat * nat => nat"} $
        (@{term "snd :: comma_boundary_kind * (nat * nat) => nat * nat"} $ q)
      fun checked_boundary q =
        let
          val (kind,coordinates) = HOLogic.dest_prod q
          val (digit,phase) = HOLogic.dest_prod coordinates
          val a = number digit
          val r = number phase
          val _ = if (kind = @{term Comma_N} orelse kind = @{term Comma_Z})
              andalso 2 <= a andalso a <= 9 andalso 0 <= r andalso r < 924
              andalso digit aconv nat a andalso phase aconv nat r
            then () else error "Imported comma boundary key is not canonical"
        in () end
      fun checked_outcome outcome =
        let
          val (terminal,args) = Term.strip_comb outcome
          val _ = if (terminal = @{term Comma_Fork_At} andalso length args=2)
              orelse (terminal = @{term Comma_Landmine_At} andalso length args=1)
            then () else error "Imported comma boundary trace has no complete outcome"
          val _ = if List.all canonical_natural args then ()
            else error "Imported comma boundary trace has a noncanonical outcome"
        in () end
      fun receipt_data receipt =
        let
          val theorem = (case receipt of Trace th => th | Semantic th => th)
          val proposition = Thm.prop_of theorem
          val _ = if Thm.nprems_of theorem = 0 andalso null (Thm.hyps_of theorem)
              andalso null (Term.add_frees proposition [])
              andalso null (Term.add_vars proposition [])
            then () else error "Imported comma boundary trace is not a closed instance"
          val (head,args) = Term.strip_comb (HOLogic.dest_Trueprop proposition)
          val (q,outcome) = (case receipt of
            Trace _ =>
              let
                val _ = if head = @{term comma_round_reaches} andalso length args = 3
                  then () else error "Imported comma boundary trace has the wrong theorem head"
                val (initial,initial_args) = Term.strip_comb (nth args 1)
                val _ = if initial = @{term comma_finite_initial} andalso length initial_args = 1
                  then () else error "Imported comma trace has no exact boundary source"
                val q = hd initial_args
                val _ = if hd args aconv phase_of q then ()
                  else error "Imported comma trace has a different source phase"
              in (q,nth args 2) end
          | Semantic _ =>
              if head = @{term comma_boundary_summary_semantics} andalso length args = 2
              then (hd args,nth args 1)
              else error "Imported comma boundary trace has the wrong semantic theorem head")
          val _ = checked_boundary q
          val _ = checked_outcome outcome
        in (q,outcome,theorem) end
      fun add_boundary receipt table =
        let
          val (q,outcome,theorem) = receipt_data receipt
          val checked_theorem = certify theorem
          val checked = (case receipt of Trace _ => Trace checked_theorem
            | Semantic _ => Semantic checked_theorem)
        in case Termtab.lookup table q of
          NONE => Termtab.update (q,checked) table
        | SOME old =>
            let val (_,old_outcome,_) = receipt_data old
            in if outcome aconv old_outcome then
                (case checked of Semantic _ => Termtab.update (q,checked) table | Trace _ => table)
              else error "Conflicting checked outcomes for one comma boundary source"
            end
        end
      val boundaries = Unsynchronized.ref
        (fold (add_boundary o Semantic) (Named_Theorems.get ctxt
          @{named_theorems comma_completed_boundary_semantics})
          (fold (add_boundary o Trace) (Named_Theorems.get ctxt
            @{named_theorems comma_completed_boundary_traces}) Termtab.empty))
      val boundary_retained = Unsynchronized.ref (Termtab.size (!boundaries))
      val boundary_hits = Unsynchronized.ref 0
      val boundary_retrievals = Unsynchronized.ref 0
      val boundary_misses = Unsynchronized.ref 0
      val round_evaluations = Unsynchronized.ref 0

      (* Cold construction uses the kernel's checked local phase transport.
         Retain only the completed boundary, not every offset-restored suffix:
         those suffixes had no hits on the 314-edge return. *)
      fun reached phase initial =
        let
          fun seek source active stack =
            let
              val _ = if Termtab.defined active source then
                error "Nonterminating comma macro under exact source key" else ()
              val expression = @{term comma_fast_round_aux} $ nat 9 $
                nat phase $ source
              val _ = round_evaluations := !round_evaluations + 1
              val result = eq expression
              val fact = certify (result RS @{thm meta_eq_to_obj_eq})
              val equality = HOLogic.dest_eq
                (HOLogic.dest_Trueprop (Thm.prop_of fact))
              val _ = if #1 equality aconv expression andalso
                  Thm.nprems_of fact = 0 andalso null (Thm.hyps_of fact)
                then () else error "Comma round evaluation lost its source binding"
              val value = Thm.term_of (Thm.rhs_of result)
              val (constructor,args) = Term.strip_comb value
            in
              if constructor = @{term Comma_Round_Cross} then
                seek (hd args) (Termtab.update (source,()) active) (fact::stack)
              else
                let
                  val terminal = if constructor = @{term Comma_Round_Fork} then
                      fact RS @{thm comma_round_reaches.fork}
                    else if constructor = @{term Comma_Round_Landmine} then
                      fact RS @{thm comma_round_reaches.landmine}
                    else error "Invalid comma boundary macro"
                in fold (fn edge => fn child =>
                  @{thm comma_round_reaches.crossing} OF [edge,child])
                  stack terminal |> certify end
            end
        in seek initial Termtab.empty [] end

      fun as_round_outcome finite =
        let
          val (constructor,args) = Term.strip_comb finite
        in
          if constructor = @{term Comma_Fork_At} then
            @{term Comma_Round_Fork} $ hd args $ nth args 1
          else if constructor = @{term Comma_Landmine_At} then
            @{term Comma_Round_Landmine} $ hd args
          else error "A boundary tail must finish at a fork or landmine"
        end

      fun boundary q =
        let
          val phase_term = phase_of q
          val phase = number (Thm.term_of (Thm.rhs_of
            (Simplifier.rewrite arithmetic (Thm.cterm_of ctxt phase_term))))
          val initial_term = @{term comma_finite_initial} $ q
          (* This lookup precedes source expansion and every fast-round call.
             The theorem collection is scoped to the importing proof context. *)
          val cached = Termtab.lookup (!boundaries) q
          val trace = (case cached of
              SOME theorem =>
                (boundary_retrievals := !boundary_retrievals + 1; theorem)
            | NONE =>
                let
                  val _ = boundary_misses := !boundary_misses + 1
                  val initial = Thm.term_of (Thm.rhs_of
                    (Simplifier.rewrite arithmetic (Thm.cterm_of ctxt initial_term)))
                  val raw = reached phase initial
                  val (_,args) = Term.strip_comb
                    (HOLogic.dest_Trueprop (Thm.prop_of raw))
                  val theorem = prove (HOLogic.mk_Trueprop
                    (@{term comma_round_reaches} $ phase_term $ initial_term $
                      nth args 2)) [raw]
                  val _ = if !boundary_retained < 14784 then
                      (boundaries := add_boundary (Trace theorem) (!boundaries);
                       boundary_retained := !boundary_retained + 1)
                    else ()
                in Trace theorem end)
          val (_,finite,theorem) = receipt_data trace
          val outcome = as_round_outcome finite
          val valid = prove (HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ q)) []
          val (defined,macro) = (case trace of
              Trace _ => (@{thm comma_round_reaches_macro(1)} OF [valid,theorem],
                          @{thm comma_round_reaches_macro(2)} OF [valid,theorem])
            | Semantic _ =>
                (@{thm comma_source_boundary_receipt(1)} OF [theorem],
                 @{thm comma_source_boundary_receipt(2)} OF [theorem]))
          val _ = if is_some cached then boundary_hits := !boundary_hits + 1 else ()
        in {valid=valid, trace=trace, defined=defined, macro=macro,
            outcome=outcome, finite_outcome=finite, phase=phase} end

      fun report () = #stats core () ^
        " return_cert_ms=" ^ LargeInt.toString (#milliseconds (certification ())) ^
        " completed_boundary_hits=" ^ Int.toString (!boundary_hits) ^
        " completed_boundary_retrievals=" ^ Int.toString (!boundary_retrievals) ^
        " completed_boundary_misses=" ^ Int.toString (!boundary_misses) ^
        " completed_boundary_retained=" ^ Int.toString (!boundary_retained) ^
        " boundary_round_evaluations=" ^ Int.toString (!round_evaluations)
    in
      {boundary=boundary, prove=prove, arithmetic=arithmetic, certify=certify,
       eq=eq, report=report,
       boundary_work=fn () => (!boundary_hits,!boundary_misses,!round_evaluations),
       boundary_traces=fn () => map_filter (fn (_,Trace th) => SOME th | _ => NONE)
         (Termtab.dest (!boundaries))}
    end

end
