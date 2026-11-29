(* Proof-producing source-row construction. Local clock cases are checked one
   at a time; no simplifier is asked to evaluate the recursive source row. *)
structure Comma_Boundary_Raw_Row =
struct
  (* Reuse checked closed source steps inherited from earlier boundary sessions.
     Each lookup revalidates the exact requested equation in source_step. *)
  val step_cache = Unsynchronized.ref (Termtab.empty : thm Termtab.table)

  fun make ctxt session root parent =
    let
      val clock = Comma_Guarded_Clock_Conversion.make ctxt {max_nodes=8192}
      val guards = #guards clock
      val endpoint = Comma_Semantic_Program_Arithmetic.make ctxt
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val period_context = arithmetic |> Simplifier.add_simps @{thms
        comma_guard_program_period.simps comma_phase_core_modulus.simps comma_core_period_def}
      val terminal_context = arithmetic |> Simplifier.add_simps
        @{thms comma_guard_terminal.simps comma_shift_position.simps}
      val assemble_context = arithmetic |> Simplifier.add_simps
        @{thms list.map concat.simps append.simps upt_rec}
      val cache = Unsynchronized.ref (Termtab.empty : thm Termtab.table)
      val step_hits = Unsynchronized.ref 0
      val active = Unsynchronized.ref Termtab.empty
      val rounds = Unsynchronized.ref 0
      val branches = Unsynchronized.ref 0
      val cache_hits = Unsynchronized.ref 0
      val zero = HOLogic.mk_number @{typ nat} 0
      fun nat n = HOLogic.mk_number @{typ nat} n
      fun natural label value =
        (case try HOLogic.dest_number value of
          SOME (typ, n) => if typ = @{typ nat} andalso n >= 0 then n
            else error (label ^ " is not a natural numeral")
        | NONE => error (label ^ " is not a natural numeral"))
      fun exact label request theorem =
        let
          val _ = if Thm.term_of (Thm.lhs_of theorem) aconv request andalso
              null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
              null (Thm.tpairs_of theorem) then ()
            else error (label ^ " changed its exact source request")
        in theorem end
      fun eval context label request = exact label request
        (Simplifier.rewrite context (Thm.cterm_of ctxt request))
      fun source_step request =
        (case Termtab.lookup (!step_cache) request of
          SOME theorem => (step_hits := !step_hits + 1; exact "cached source step" request theorem)
        | NONE => let
            val theorem = eval (#context endpoint) "source step" request
            val _ = step_cache := Termtab.update (request,theorem) (!step_cache)
          in theorem end)
      fun nonzero bits =
        let
          val _ = if natural "active guard" bits > 0 then () else error "inactive source branch"
          val proposition = HOLogic.mk_Trueprop (HOLogic.mk_not (HOLogic.mk_eq (bits,zero)))
        in Goal.prove ctxt [] [] proposition
          (fn {context,...} => simp_tac (Comma_Entry_Arithmetic.natural_context context) 1) end
      fun request program shift support =
        @{term comma_guarded_round_rows} $ program $ shift $ support
      fun branch_request program shift support slot =
        @{term comma_boundary_raw_clock_branch} $ program $ shift $ support $ slot
      fun guard_result program support slot period_eq =
        let
          val period_value = Thm.term_of (Thm.rhs_of period_eq)
          val residue_head = @{term comma_guard_residue}
          val residue = residue_head $ period_value $ slot
          val source_residue = Thm.combination
            (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt residue_head)) period_eq)
            (Thm.reflexive (Thm.cterm_of ctxt slot))
          val residue_eq = Thm.transitive source_residue (#convert clock (Thm.cterm_of ctxt residue))
          val residue_bits = Thm.term_of (Thm.rhs_of residue_eq)
          val conjunction = Term.head_of @{term "a AND b :: nat"}
          val source_guard = Thm.combination
            (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt conjunction))
              (Thm.reflexive (Thm.cterm_of ctxt support))) residue_eq
          val checked_and = #theorem (#mask_and guards support residue_bits)
          val result = Thm.transitive source_guard checked_and
          val expected = conjunction $ support $
            (residue_head $ (@{term comma_guard_program_period} $ program) $ slot)
        in exact "source guard" expected result end
      fun validate_rows theorem =
        let
          val (lhs,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of theorem))
          val rows = HOLogic.dest_list rhs
          fun naturals label args = List.app (fn arg => ignore (natural label arg)) args
          fun validate row =
            let
              val (mask,result) = HOLogic.dest_prod row
              val _ = if natural "published guard" mask > 0 then ()
                else error "zero guard published in boundary row"
            in
              (case strip_comb result of
                (Const (name,_),[position]) =>
                  if name = @{const_name Comma_Round_Cross} then
                    (case strip_comb position of
                      (Const (kind,_),args) =>
                        if (kind = @{const_name Comma_Entry} orelse kind = @{const_name Comma_Near})
                          andalso length args = 3 then naturals "crossing position" args
                        else error "foreign crossing position"
                    | _ => error "unreduced crossing position")
                  else if name = @{const_name Comma_Round_Landmine} then naturals "landmine offset" [position]
                  else error "foreign unary boundary outcome"
              | (Const (name,_),[digit,shift]) =>
                  if name = @{const_name Comma_Round_Fork} then naturals "fork" [digit,shift]
                  else error "foreign binary boundary outcome"
              | (Const (name,_),[]) =>
                  if name = @{const_name Comma_Round_Invalid} then ()
                  else error "foreign nullary boundary outcome"
              | _ => error "boundary outcome is not fully reduced")
            end
          val _ = List.app validate rows
        in (lhs,rows) end
      fun issue program shift support =
        let
          val key = request program shift support
          fun check theorem =
            let
              val (lhs,_) = validate_rows theorem
              val _ = if lhs aconv key andalso null (Thm.hyps_of theorem) andalso
                  Thm.nprems_of theorem = 0 then ()
                else error "source row theorem changed its request"
            in theorem end
        in
          (case Termtab.lookup (!cache) key of
            SOME theorem => (cache_hits := !cache_hits + 1; check theorem)
          | NONE =>
            let
              val _ = if Termtab.defined (!active) key then error "cyclic source program" else ()
              val _ = active := Termtab.update (key,()) (!active)
              val outcome = Exn.capture (fn () => let
              val _ = rounds := !rounds + 1
              val period_request = @{term comma_guard_program_period} $ program
              val period_eq = eval period_context "source period" period_request
              val period = natural "source period" (Thm.term_of (Thm.rhs_of period_eq))
              val _ = if period > 0 andalso 924 mod period = 0 then ()
                else error "source period is outside the admitted clock"
              fun branch number =
                Comma_Proof_Profile.detail_scope session
                  "source-row" (SOME root) parent "local-slot" (fn _ =>
                let
                  val _ = branches := !branches + 1
                  val slot = nat number
                  val expected = branch_request program shift support slot
                  val guard_eq = guard_result program support slot period_eq
                  val bits = Thm.term_of (Thm.rhs_of guard_eq)
                  val guard_fact = guard_eq RS @{thm meta_eq_to_obj_eq}
                  val step_request = @{term comma_phase_program_step_at} $ program $ slot $ shift
                  fun terminal rule step_eq =
                    let
                      val raw = rule OF [guard_fact,nonzero bits,step_eq RS @{thm meta_eq_to_obj_eq}]
                      val normalized = Conv.fconv_rule (Simplifier.rewrite terminal_context) raw
                      val (lhs,_) = validate_rows normalized
                      val _ = if lhs aconv expected then ()
                        else error "terminal branch changed its request"
                    in normalized end
                in
                  if natural "source guard" bits = 0 then
                    let
                      val empty = Drule.infer_instantiate ctxt
                        [(("shift",0),Thm.cterm_of ctxt shift)]
                        @{thm comma_boundary_raw_branch_empty}
                      val fact = empty OF [guard_fact]
                      val (lhs,_) = validate_rows fact
                      val _ = if lhs aconv expected then () else error "empty branch changed its request"
                    in fact end
                  else
                    let
                      val step_eq = source_step step_request
                      val (head,args) = strip_comb (Thm.term_of (Thm.rhs_of step_eq))
                    in
                      (case (head,args) of
                        (Const (name,_),[child,child_shift]) =>
                          if name = @{const_name Comma_Program_Goto} then
                            let
                              val raw = @{thm comma_boundary_raw_branch_goto} OF
                                [guard_fact,nonzero bits,step_eq RS @{thm meta_eq_to_obj_eq}]
                              val child_row = issue child child_shift bits
                              val theorem = Thm.transitive (raw RS @{thm eq_reflection})
                                (child_row RS @{thm eq_reflection}) RS @{thm meta_eq_to_obj_eq}
                              val (lhs,_) = validate_rows theorem
                              val _ = if lhs aconv expected then ()
                                else error "Goto branch changed its source request"
                            in theorem end
                          else if name = @{const_name Comma_Program_Exit} then
                            terminal @{thm comma_boundary_raw_branch_exit} step_eq
                          else if name = @{const_name Comma_Program_Fork} then
                            terminal @{thm comma_boundary_raw_branch_fork} step_eq
                          else error "source step issued a foreign two-argument action"
                      | (Const (name,_),[_]) =>
                          if name = @{const_name Comma_Program_Landmine} then
                            terminal @{thm comma_boundary_raw_branch_landmine} step_eq
                          else error "source step issued a foreign one-argument action"
                      | (Const (name,_),[]) =>
                          if name = @{const_name Comma_Program_Invalid} then
                            terminal @{thm comma_boundary_raw_branch_invalid} step_eq
                          else error "source step issued a foreign nullary action"
                      | _ => error "source step did not reduce to an action")
                    end
                end)
              val receipts = map branch (0 upto (period-1))
              val outer = Drule.infer_instantiate ctxt
                [(("program",0),Thm.cterm_of ctxt program),
                 (("shift",0),Thm.cterm_of ctxt shift),
                 (("support",0),Thm.cterm_of ctxt support)]
                @{thm comma_boundary_raw_round_branches}
              val assemble = assemble_context |> Simplifier.add_simps (period_eq::receipts)
              val result = check (Conv.fconv_rule (Simplifier.rewrite assemble) outer)
              in result end) ()
              val _ = active := Termtab.delete key (!active)
              val result = Exn.release outcome
              val _ = cache := Termtab.update (key,result) (!cache)
            in result end)
        end
      fun counts () = "boundary_rounds=" ^ Int.toString (!rounds) ^
        " boundary_branches=" ^ Int.toString (!branches) ^
        " boundary_cache_hits=" ^ Int.toString (!cache_hits) ^
        " boundary_step_cache_hits=" ^ Int.toString (!step_hits)
    in {issue=issue,guards=guards,counts=counts} end
end
