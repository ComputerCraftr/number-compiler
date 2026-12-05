structure Comma_Decade_Summary_Kernel =
struct
  type lens_stats = {lookups: int, hits: int, misses: int,
    publications: int, failures: int, retained: int}
  type engine = {context: Proof.context, stats: unit -> string,
    certify: thm -> thm, transport: string -> term -> thm option,
    lens_stats: unit -> lens_stats}

  fun make ctxt =
    let
      val (certify, _) = Comma_Entry_Arithmetic.make_certifier ctxt
      (* Coordinate lenses are immutable theorem templates. Build a demanded
         offset once; engine setup and unrelated offset requests do no proof
         work. The control memo still retains the exact receiving occurrence. *)
      val orbit_context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms comma_offset_representative_def comma_offset_representatives_def
          comma_offset_orbit_def comma_digit_orbit_sum_def power2_eq_square
          nth_Cons' of_nat_numeral of_nat_0 of_nat_1
          zmod_zminus1_eq_if zmod_zminus2_eq_if}
      fun lens x =
        let
          val rule = Drule.infer_instantiate ctxt
            [(("x",0), Thm.cterm_of ctxt (HOLogic.mk_number @{typ nat} x))]
            @{thm comma_fast_decade_control_orbit_representative}
          val bound = Goal.prove ctxt [] []
            (HOLogic.mk_Trueprop (@{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $
              HOLogic.mk_number @{typ nat} x $ @{term "90::nat"}))
            (fn _ => simp_tac orbit_context 1)
          val admitted = rule OF [bound]
          val reduced = Conv.fconv_rule
            (Conv.arg_conv (Conv.arg_conv (Simplifier.rewrite orbit_context))) admitted
        in certify reduced end
      val lenses = Array.array (91, NONE: thm option)
      val lens_lookups = Unsynchronized.ref 0
      val lens_hits = Unsynchronized.ref 0
      val lens_misses = Unsynchronized.ref 0
      val lens_publications = Unsynchronized.ref 0
      val lens_failures = Unsynchronized.ref 0
      fun lens_at x =
        if x < 0 orelse x > 90 then error "Invalid decade lens offset"
        else
          let val _ = lens_lookups := !lens_lookups + 1 in
            case Array.sub (lenses, x) of
              SOME theorem => (lens_hits := !lens_hits + 1; theorem)
            | NONE =>
                let
                  val _ = lens_misses := !lens_misses + 1
                  val attempt = Exn.capture lens x
                in
                  case attempt of
                    Exn.Exn failure =>
                      (lens_failures := !lens_failures + 1; Exn.reraise failure)
                  | Exn.Res theorem =>
                      (Array.update (lenses, x, SOME theorem);
                       lens_publications := !lens_publications + 1;
                       theorem)
                end
          end
      fun lens_stats () : lens_stats =
        {lookups = !lens_lookups, hits = !lens_hits, misses = !lens_misses,
         publications = !lens_publications, failures = !lens_failures,
         retained = !lens_publications}
      val transported = Unsynchronized.ref 0
      val transport_time = Unsynchronized.ref Time.zeroTime
      fun transport name key =
        if name <> "decade" then NONE else
        (case key of
          Const (_, _) $ (Const (_, _) $ phase $ offset) =>
            (case try HOLogic.dest_number offset of
              SOME (typ,x) =>
                if typ <> @{typ nat} orelse x<0 orelse x>90 then NONE else
                let
                  val started = Time.now ()
                  val rule = Drule.infer_instantiate ctxt
                    [(("r",0), Thm.cterm_of ctxt phase)] (lens_at x)
                  val equation = rule RS @{thm eq_reflection}
                  val result = if Thm.is_reflexive equation then NONE
                    else (transported := !transported+1; SOME equation)
                  val _ = transport_time := Time.+
                    (!transport_time, Time.- (Time.now (), started))
                in result end
            | NONE => NONE)
        | _ => NONE)
      val core = Comma_Fast_Kernel.make_with_transport transport ctxt
      val (rank_lookup, rank_stats) = Comma_Decade_Rank_Lookup.make_lookup
        {numeral_context = Comma_Entry_Arithmetic.numeral_context,
         natural_context = Comma_Entry_Arithmetic.natural_context} ctxt
        @{thm comma_decade_rank_codes_def} @{thm comma_decade_rank_candidate_on_valid_def}
      val (terminal_lookup, terminal_stats) = Comma_Decade_Rank_Lookup.make_lookup
        {numeral_context = Comma_Entry_Arithmetic.numeral_context,
         natural_context = Comma_Entry_Arithmetic.natural_context} ctxt
        @{thm comma_decade_terminal_codes_def}
        @{thm comma_decade_terminal_code_candidate_on_valid_def}
      fun natural t = (case try HOLogic.dest_number t of
        SOME (typ, n) => typ = @{typ nat} andalso n >= 0
      | NONE => can HOLogic.dest_nat t)
      fun unary_proc proc_name constant pattern lookup =
        let
          fun convert ct = (case Thm.term_of ct of
              Const (name, _) $ (source as Const (constructor, _) $ r $ x) =>
                if name = constant andalso constructor = @{const_name Comma_Decade}
                    andalso natural r andalso natural x
                then SOME (lookup source RS @{thm eq_reflection}) else NONE
            | _ => NONE)
        in Simplifier.make_simproc ctxt
          {name = proc_name, kind = Simplifier.Simproc,
           lhss = [pattern], proc = fn _ => fn _ => convert, identifier = []}
        end
      val rank_proc = unary_proc "comma_summary_rank_lookup"
        @{const_name comma_decade_rank_candidate_on_valid}
        (@{term comma_decade_rank_candidate_on_valid} $ Var (("s",0), @{typ comma_decade_state}))
        rank_lookup
      val terminal_proc = unary_proc "comma_summary_terminal_lookup"
        @{const_name comma_decade_terminal_code_candidate_on_valid}
        (@{term comma_decade_terminal_code_candidate_on_valid} $ Var (("s",0), @{typ comma_decade_state}))
        terminal_lookup
      val evaluation = (#context core
        |> Simplifier.add_proc rank_proc
        |> Simplifier.add_proc terminal_proc) |> Simplifier.add_simps
        @{thms comma_fast_decade_summary_step_def comma_decade_summary_step_for_def
          comma_fast_decade_summary_range_def
          comma_decade_admitted.simps comma_decade_terminal_candidate_on_valid_def
          comma_terminal_from_code_eval}
      fun stats () =
        let val r = rank_stats (); val t = terminal_stats (); val l = lens_stats () in
          #stats core () ^
          " summary_orbit_transports=" ^ Int.toString (!transported) ^
          " summary_transport_ms=" ^ LargeInt.toString (Time.toMilliseconds (!transport_time)) ^
          " summary_lens_lookups=" ^ Int.toString (#lookups l) ^
          " summary_lens_hits=" ^ Int.toString (#hits l) ^
          " summary_lens_misses=" ^ Int.toString (#misses l) ^
          " summary_lens_publications=" ^ Int.toString (#publications l) ^
          " summary_lens_failures=" ^ Int.toString (#failures l) ^
          " summary_lens_retained=" ^ Int.toString (#retained l) ^
          " summary_rank_lookups=" ^ Int.toString (#lookups r) ^
          " summary_rank_ms=" ^ LargeInt.toString (#elapsed_ms r) ^
          " summary_terminal_lookups=" ^ Int.toString (#lookups t) ^
          " summary_terminal_ms=" ^ LargeInt.toString (#elapsed_ms t)
        end
    in {context=evaluation, stats=stats, certify=certify,
      transport=transport, lens_stats=lens_stats}: engine end

  fun range ctxt (engine: engine) (lo,hi) =
    let
      val _ = if 0 <= lo andalso lo <= hi andalso hi <= 924 then ()
        else error "Invalid summary phase range"
      fun nat n = HOLogic.mk_number @{typ nat} n
      val proposition = HOLogic.mk_Trueprop
        (@{term comma_fast_decade_summary_range} $ @{term comma_decade_rank_candidate_on_valid} $
          @{term comma_decade_terminal_candidate_on_valid} $ nat lo $ nat hi)
      val started = Time.now ()
      val evaluation_started = Time.now ()
      val theorem = Goal.prove ctxt [] [] proposition
        (fn _ => simp_tac (#context engine) 1)
      val evaluation_ms = Time.toMilliseconds (Time.- (Time.now (), evaluation_started))
      val audit_started = Time.now ()
      val audited = #certify engine theorem
      val audit_ms = Time.toMilliseconds (Time.- (Time.now (), audit_started))
      val _ = if Thm.nprems_of theorem = 0 andalso null (Thm.hyps_of theorem)
          andalso Thm.prop_of theorem aconv proposition then ()
        else error "Decade summary range is not an exact closed theorem"
      val _ = if getenv "ISABELLE_PROOF_PROFILE_LOG" = "" then () else
        Comma_Fast_Kernel.report
          ("Decade summary range lo=" ^ Int.toString lo ^
           " hi=" ^ Int.toString hi ^ " evaluation_ms=" ^
           LargeInt.toString evaluation_ms ^ " audit_ms=" ^
           LargeInt.toString audit_ms ^ " total_ms=" ^
           LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (), started))) ^
           " " ^ #stats engine ())
    in audited end

  fun join_ranges ctxt ((lo,mid,left),(mid',hi,right)) =
    if mid <> mid' then error "Nonadjacent decade summary ranges" else
    let
      fun nat n = HOLogic.mk_number @{typ nat} n
      val rule = Drule.infer_instantiate ctxt
        [(("height",0), @{cterm comma_decade_rank_candidate_on_valid}),
         (("terminal",0), @{cterm comma_decade_terminal_candidate_on_valid}),
         (("lo",0), Thm.cterm_of ctxt (nat lo)),
         (("mid",0), Thm.cterm_of ctxt (nat mid)),
         (("hi",0), Thm.cterm_of ctxt (nat hi))]
        @{thm comma_fast_decade_summary_range_join}
      val result = Simplifier.simplify
        (Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps [left,right]) rule
    in (lo,hi,result) end

  fun reduce_ranges ctxt [item] = item
    | reduce_ranges ctxt [] = error "Empty decade summary range"
    | reduce_ranges ctxt items =
        let
          fun pairs (a::b::rest) = join_ranges ctxt (a,b) :: pairs rest
            | pairs rest = rest
        in reduce_ranges ctxt (pairs items) end

  fun range_block ctxt engine (lo,hi) =
    if lo < 0 orelse lo >= hi orelse hi > 924 then
      error "Invalid nonempty decade summary block"
    else
      let
        fun certify i = (i,i+1,range ctxt engine (i,i+1))
        val (_,_,result) = reduce_ranges ctxt (map certify (lo upto (hi-1)))
        val _ = if null (Thm_Deps.all_oracles [result]) andalso
            not (Thm_Deps.has_skip_proof [result]) then ()
          else error "Decade summary block has untrusted dependencies"
      in result end
end
