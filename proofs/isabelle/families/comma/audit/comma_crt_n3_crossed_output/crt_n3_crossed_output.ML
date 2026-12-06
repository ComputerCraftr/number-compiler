(* Use one physical source and the same receiving reader as the checked
   full head comparison. The observed terminal is proved at the next clock. *)
structure Comma_CRT_N3_Crossed_Output =
struct
  open Comma_CRT_Proposals
  structure Head = Comma_CRT_Boundary_Head_Adapter
  structure Source = Comma_CRT_Source_Partition
  structure Compare = Comma_CRT_Summary_Compare
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Batch = Comma_CRT_Guard_Batch
  structure Consumer = Comma_CRT_Summary_Region_Consumer

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val {graph,heads} = Comma_CRT_Future_Head_Registry.require thy
      val publication = (case Comma_CRT_Arena_Registry.get thy of SOME arena => arena
        | NONE => error "North-three crossed output lacks the receiving arena")
      val {summary=arena,roots,...} = publication
      val {summary=summary_reader,...} = Consumer.functions (#control publication) arena roots
      val reference = @{thm comma_crt_future_head_outcome_named}
      val _ = if Term.exists_subterm (fn term =>
          Envir.beta_eta_contract term aconv Envir.beta_eta_contract summary_reader)
          (Thm.concl_of reference) then ()
        else error "North-three crossed output has a foreign receiving reader"
      val head = the (find_first (fn (row: Head.head) =>
        #side row = Source.North andalso #digit row = 3) heads)
      val root = the (find_first (fn (row: Batch.root) => #offset row = 25) roots)
      val source = the_single (Comma_CRT_Physical_Head_Readout.issue ctxt [(Source.North,3)])
      val controls = @{term comma_crt_checked_head_controls}
      val control = @{term comma_crt_source_control_reader} $ controls
      val output = @{term comma_crt_source_output_reader} $ summary_reader $ controls
      val north = @{term Comma_N}
      val work = Unsynchronized.ref 0
      fun reserve () = if !work < 250 then work := !work+1
        else error "Crossed output exceeded its checked reader budget"
      fun clock p = @{term comma_summary_clock_of} $ nat p
      fun instantiate entries theorem = Drule.infer_instantiate ctxt
        (map (fn (name,t) => ((name,0),Thm.cterm_of ctxt t)) entries) theorem
      fun exact label rules proposition = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop proposition)
        (fn _ => simp_tac rules 1 THEN (fn st => if Thm.nprems_of st = 0 then Seq.single st
          else error (label ^ ": " ^
            Syntax.string_of_term ctxt (Thm.term_of (Thm.cprem_of st 1)))))
      val box_rules = ctxt |> Simplifier.add_simps
        @{thms comma_summary_clock_of_def comma_crt_box_def comma_crt_all_four
          comma_crt_axis_def nth_Cons'}
      fun equal p actual declaration =
        let
          val masks = map (fn width => Integer.pow (p mod width) 2) domains
          val guard = @{term comma_crt_box} $ Cofactor.guard masks
          val inside = exact "crossed output guard" box_rules (HOLogic.mk_mem (clock p,guard))
          val literal = materialize ctxt 1 [declaration]
          val expected: Compare.reader = {arena=literal,id=0,receiving=false}
          val read = #proof (Compare.compare_counted reserve ctxt masks I actual expected)
        in instantiate [("crt_clock",clock p)] read OF [inside] end
      val current: Compare.reader = {arena=graph,id= #control head,receiving=false}
      val receiver: Compare.reader = {arena=arena,id= #summary root,receiving=false}
      fun scenario (p,terminal_code) =
        let
          val selected = equal p current (Items [String "cross",Number 25])
          val physical = instantiate [("crt_phase",nat p)] source
            |> Simplifier.simplify (put_simpset HOL_basic_ss ctxt |>
              Simplifier.add_simp @{thm comma_summary_clock_924})
          val crossing = (@{thm trans} OF [physical RS @{thm sym},selected])
            RS @{thm option.inject[THEN iffD1]}
          val next = p+1
          val receiving = equal next receiver (Items [String "summary",Number 0,Number terminal_code])
          val (_,present) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of receiving))
          val (_,result) = Term.dest_comb present
          val (_,terminal) = HOLogic.dest_prod result
          val next_clock = @{term comma_summary_clock_next} $ clock p
          val shift = exact "crossed output clock"
            (ctxt |> Simplifier.add_simps @{thms comma_summary_clock_next_exact})
            (HOLogic.mk_eq (next_clock,clock next))
          val summary_at = summary_reader $ next_clock $ nat 25 |> Envir.beta_norm
          val receiver_rules = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
            (@{thms if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
              num.simps simp_thms option.case id_apply} @ [shift,receiving])
          val read = exact "crossed output exact receiver" receiver_rules (HOLogic.mk_eq (summary_at,result))
          val q = HOLogic.mk_prod (north,HOLogic.mk_prod (nat 3,nat p))
          val valid = exact "crossed output physical source"
            (ctxt |> Simplifier.add_simps @{thms comma_boundary_valid_def})
            (@{term comma_boundary_valid} $ q)
          val projection = instantiate [("q",q),("summary",summary_reader)]
            @{thm comma_crt_source_head_projection} OF [valid]
          val rule = instantiate [("summary",summary_reader),("control",control),("output",output),
            ("kind",north),("digit",nat 3),("p",nat p),("offset",nat 25),("h",nat 0),("t",terminal)]
            @{thm comma_crt_crossed_source_output}
        in [rule OF [projection,crossing,read],crossing,read] end
      val proofs = maps scenario [(9,6),(57,7)]
      val _ = writeln ("North-three crossed outputs used " ^ Int.toString (!work) ^ " checked reader comparisons")
    in #2 (Local_Theory.note ((Binding.name "comma_crt_n3_crossed_outputs",[]),proofs) lthy) end
end
