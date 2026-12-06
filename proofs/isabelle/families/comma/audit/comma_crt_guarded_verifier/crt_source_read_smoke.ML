fun prove_crt_source_boundary lthy =
let
  open Comma_CRT_Proposals

  fun checked_first_crossing ctxt =
    let
      val prepared = Comma_CRT_Entry_Guard.prepare ctxt
      val issue = Comma_CRT_Source_Read.issue ctxt prepared
      fun exact_at phase start masks =
        let
          val {action,chart_actions} =
            issue masks start
          val concrete = Drule.infer_instantiate ctxt
            [(("crt_phase",0),Thm.cterm_of ctxt (nat phase))] action
          val admitted = Goal.prove ctxt [] [] (hd (Thm.prems_of concrete))
            (fn {context,...} => simp_tac (context |> Simplifier.add_simps
              @{thms comma_summary_clock_of_def comma_crt_box_def comma_crt_axis_def
                comma_crt_all_four nth_Cons'}) 1)
        in (concrete OF [admitted],chart_actions) end
      fun control_at phase offset masks expected =
        let
          val (action,chart_actions) =
            exact_at phase (Comma_CRT_Source_Charts.Entry (1,0,offset)) masks
          val exact = @{thm comma_crt_chart_readout} OF [action]
          val state = @{term Comma_Decade} $ nat phase $ nat offset
          val readout = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (@{term comma_decade_control} $ state,expected))
          val control_fact = Goal.prove ctxt [] [] readout (fn {context,...} =>
            resolve_tac context [@{thm trans} OF [exact]] 1 THEN
            simp_tac (context |> Simplifier.add_simps @{thms comma_decade_root_admitted_def}) 1)
        in (control_fact,chart_actions) end
      val (cross,first) = control_at 11 68 [10,4,127,1]
        (@{term Comma_Decade_Continue} $ (@{term Comma_Decade} $ nat 12 $ nat 90))
      val (stop,second) = control_at 12 90 [5,1,127,2]
        (@{term Comma_Decade_Fork} $ nat 4 $ nat 0)
      val summary = @{thm comma_decade_exact_summary.crossing} OF
        [cross, @{thm comma_decade_exact_summary.fork} OF [stop]]
      val (initial_read,entry) =
        exact_at 10 (Comma_CRT_Source_Charts.Entry (2,0,0)) [4,2,8,1024]
      val expected = @{prop "comma_summary_chart_control 10 (Comma_Entry 2 0 0) =
        Comma_Round_Cross (Comma_Entry 1 1 68)"}
      val initial = Goal.prove ctxt [] [] expected (fn {context,...} =>
        simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simps [initial_read]) 1)
      val declarations =
        [Items [String "cross",Number 90],Items [String "cross",Number 68],
         Items [String "branch",Number 0,
           Items [Items [Number 10,Number 0],Items [Number 5,Number 1]]]]
      val (graph,reader_ctxt) = materialize_in true ctxt 3 declarations
      val bind = Comma_CRT_Source_Read.authenticate_control reader_ctxt prepared
      val {proof=bound,...} = bind graph [10,4,127,1] 2 0 68
      val observed = Assumption.export reader_ctxt ctxt bound
      fun refuse clip node offset =
        (case Exn.capture (fn () => bind graph clip 2 node offset) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT reader accepted a mismatched source or guard")
      val _ = refuse [10,4,127,1] 1 68
      val _ = refuse [15,4,127,1] 0 68
      val mutant = materialize ctxt 3
        [Items [String "cross",Number 68],Items [String "cross",Number 90],
         Items [String "branch",Number 0,
           Items [Items [Number 10,Number 0],Items [Number 5,Number 1]]]]
      val _ = (case Exn.capture (fn () =>
          Comma_CRT_Source_Read.authenticate_control ctxt prepared mutant [10,4,127,1] 2 0 68) () of
        Exn.Exn (ERROR _) => ()
        | _ => error "An internally consistent control graph changed the physical receiving offset")
      (* Both physical responses occur, while the mod-7 coordinate is free. *)
      fun fork_or_cross other = materialize ctxt 4
        [Items [String "stop",Number other],Items [String "cross",Number 36],
         Items [String "branch",Number 3,
           Items [Items [Number 1983,Number 0],Items [Number 64,Number 1]]],
         Items [String "cross",Number 90]]
      val mixed = [4,1,127,66]
      val check = Comma_CRT_Source_Partition.make ctxt prepared (fork_or_cross 2)
      val {proof=partition,splits,...} = check 250 2 mixed 6
      val _ = if splits > 0 then () else error "Mixed Entry guard did not open its selector"
      val {proof=narrow,source_work,...} = check 250 1 [4,1,127,64] 6
      val _ = if #near_issued source_work = 0 andalso #near_reused source_work > 0 then ()
        else error "A covered source branch reissued authenticated Near steps"
      val {proof=other_root,...} = check 250 3 [10,4,127,1] 68
      fun refuse_partition f =
        (case Exn.capture f () of
          Exn.Exn (ERROR _) => ()
        | _ => error "CRT source partition accepted an incorrect or unbudgeted response")
      val _ = refuse_partition (fn () =>
        Comma_CRT_Source_Partition.check ctxt prepared (fork_or_cross 5) 250 2 mixed 6)
      val _ = refuse_partition (fn () => check 1 2 mixed 6)
      val _ = refuse_partition (fn () => check 250 1 [10,4,127,1] 68)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "Exact source-derived first crossing and ordered terminal"
        [initial,cross,stop,summary,observed,partition,narrow,other_root]
      val _ = (case Exn.capture (issue [15,7,127,2047]) (Comma_CRT_Source_Charts.Entry (1,0,68)) of
        Exn.Exn (ERROR _) => ()
        | _ => error "A multivalued source guard issued one Entry destination")
    in writeln ("Verified exact source summary over " ^ Int.toString (entry+first+second) ^
      " ordered chart actions"); [initial,cross,stop,summary,observed,partition,narrow,other_root] end

in
  #2 (Local_Theory.note ((Binding.name "comma_crt_source_boundary_actions", []),
    checked_first_crossing (Local_Theory.target_of lthy)) lthy)
end
