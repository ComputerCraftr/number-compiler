(* Bind the checked dispatcher to its physical initial-source readout. *)
structure Comma_CRT_N2_Checked_Writer =
struct
  open Comma_CRT_Proposals
  structure Compare = Comma_CRT_Summary_Compare
  structure Cofactor = Comma_CRT_Guarded_Cofactor

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val north = @{term Comma_N}
      val digit = nat 2
      val phase = 10
      val clock = @{term comma_summary_clock_of} $ nat phase
      val state = HOLogic.mk_prod (north,HOLogic.mk_prod (digit,nat phase))
      fun instantiate pairs thm =
        Drule.infer_instantiate ctxt
          (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) pairs) thm
      fun exact rules goal = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop goal)
        (fn _ => SOLVED' (simp_tac (ctxt |> Simplifier.add_simps rules)) 1)
      val source = exact @{thms comma_boundary_valid_def}
        (@{term comma_boundary_valid} $ state)
      val projected = instantiate [("q",state)] @{thm comma_crt_complete_source_output_projection}
        OF [source]
      val {graph,root,...} =
        Comma_CRT_Future_Head_Outcomes.require thy Comma_CRT_Source_Partition.North 2
      val reader: Compare.reader = {arena=graph,id=root,receiving=false}
      val head = Thm.term_of (#read (get graph root))
      fun matches fact =
        let
          val (lhs,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
          val (_,args) = Term.strip_comb lhs
        in (case args of
            [_,kind,leading,query] =>
              kind aconv north andalso leading aconv digit andalso rhs aconv (head $ query)
          | _ => false) end
      val dispatch = the_single (filter matches @{thms comma_crt_source_output_dispatch})
      val dispatch_at = instantiate [("c",clock)] dispatch
      val masks = map (fn width => Integer.pow (phase mod width) 2) domains
      val admitted = exact @{thms comma_summary_clock_of_def comma_crt_box_def
          comma_crt_all_four comma_crt_axis_def nth_Cons'}
        (HOLogic.mk_mem (clock,@{term comma_crt_box} $ Cofactor.guard masks))
      fun compare count terminal =
        let
          val literal = materialize ctxt 1 [Items [String "summary",Number count,Number terminal]]
          val wanted: Compare.reader = {arena=literal,id=0,receiving=false}
          val work = Unsynchronized.ref 0
          fun reserve () = if !work < 64 then work := !work+1
            else error "Initial fork exceeded its guarded comparison budget"
          val checked = #proof (Compare.compare_counted reserve ctxt masks I reader wanted)
          val at_clock = instantiate [("crt_clock",clock)] checked OF [admitted]
        in (at_clock,!work) end
      val (actual,issued) = compare 2 7
      val _ = Comma_Proof_Profile.report
        ("Initial Comma fork guarded comparisons issued=" ^ Int.toString issued)
      val read = @{thm trans} OF [dispatch_at,actual]
      val (_, projection_args) = Term.strip_comb (HOLogic.dest_Trueprop (Thm.concl_of projected))
      val (dispatch_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of dispatch_at))
      val _ = (case projection_args of [_,_,registered,root_state] =>
          if root_state aconv state andalso registered $ north $ digit $ clock aconv dispatch_lhs
          then () else error "Initial fork projection uses another registered reader"
        | _ => error "Initial fork source projection is malformed")
      fun reject count terminal =
        (case Exn.capture (fn () => compare count terminal) () of
            Exn.Exn (ERROR _) => ()
          | Exn.Exn exn => Exn.reraise exn
          | Exn.Res _ => error "Initial fork admitted a changed height or terminal")
      val _ = reject 1 7
      val _ = reject 2 6
      val binding = @{thm conjI} OF [projected,read]
    in #2 (Local_Theory.note ((Binding.name "comma_crt_n2_phase10_source_output",[]),
      [binding]) lthy) end
end
