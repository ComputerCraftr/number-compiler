fun prove_crt_source_boundary lthy =
let
  open Comma_CRT_Proposals

  fun checked_first_crossing ctxt =
    let
      val prepared = Comma_CRT_Entry_Guard.prepare ctxt
      val issue = Comma_CRT_Source_Read.issue ctxt prepared
      val selector_probe_start = Time.now ()
      val {move=probe_move,stats=probe_stats,...} = Comma_CRT_Source_Read.source ctxt prepared
      fun selected masks =
        (case probe_move masks (Comma_CRT_Source_Charts.Entry (4,0,0)) of
          Comma_CRT_Source_Read.Step (SOME target,thm) =>
            if null (Thm.prems_of thm) then error "Physical Entry step lost its source guard"
            else (Comma_CRT_Source_Charts.chart_term target,thm)
        | _ => error "Expected a single selected Entry step")
      val (even0,even0_fact) = selected [1,1,127,2047]
      val (even2,even2_fact) = selected [4,2,127,2047]
      val shared = probe_stats ()
      val (odd,odd_fact) = selected [2,1,127,2047]
      val separated = probe_stats ()
      val probe_elapsed = Time.toMilliseconds (Time.- (Time.now (),selector_probe_start))
      val _ = if #selector_issued shared = 1 andalso #selector_reused shared = 1 andalso
          #selector_issued separated = 2 then ()
        else error "Equivalent Entry selectors did not share exactly one canonical proof"
      val _ = if even0 aconv even2 andalso not (odd aconv even0) andalso
          not (Thm.prop_of even0_fact aconv Thm.prop_of even2_fact) then ()
        else error "Entry selector did not preserve geometry and separate source guards"
      val _ = writeln ("CRT Entry selector work: equal-response issues=" ^
        Int.toString (#selector_issued shared) ^ " hits=" ^ Int.toString (#selector_reused shared) ^
        " after distinct residue=" ^ Int.toString (#selector_issued separated) ^
        " acquisition_ms=" ^ LargeInt.toString probe_elapsed)
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "Guarded Entry selector comparison" [even0_fact,even2_fact,odd_fact]
      (* The same receiving chart can carry two different physical weights.
         The offsets differ by one 60-unit, two-step cycle. *)
      val weight_context = ctxt |> Simplifier.add_simps
        (#periods prepared @ #cycle_lengths prepared @ #powers prepared @ #short_periods prepared @
          Comma_Entry_Arithmetic.signed_scalar_rules @
          @{thms comma_weighted_step_def comma_weighted_step_with_headroom_def
            comma_finite_headroom_def comma_finite_guard_extra_def comma_power_residue_def
            comma_chart_weight_value_def Let_def})
      val weighted_steps = map (fn goal => Goal.prove ctxt [] [] goal
        (fn _ => SOLVED' (simp_tac weight_context) 1))
        [@{prop "comma_weighted_step 5 (Comma_Entry 5 0 0) =
          Comma_WNext (Comma_Near 5 0 40) (Comma_Chart_Weight 2 0 (-80) 60)"},
         @{prop "comma_weighted_step 5 (Comma_Entry 5 0 60) =
          Comma_WNext (Comma_Near 5 0 40) (Comma_Chart_Weight 2 0 (-200) 60)"},
         @{prop "comma_chart_weight_value 5 (Comma_Chart_Weight 2 0 (-80) 60) =
           Suc (Suc (comma_chart_weight_value 5 (Comma_Chart_Weight 2 0 (-200) 60)))"}]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "Equal Entry receiver with different durations" weighted_steps
      val phase = Free ("crt_phase",@{typ nat})
      fun bind_phase r theorem = Drule.infer_instantiate ctxt
        [(("crt_phase",0),Thm.cterm_of ctxt r)] theorem
      fun at_phase r theorem =
        let
          val concrete = bind_phase (nat r) theorem
          val admitted = Goal.prove ctxt [] [] (hd (Thm.prems_of concrete))
            (fn {context,...} => simp_tac (context |> Simplifier.add_simps
              @{thms comma_summary_clock_of_def comma_crt_box_def comma_crt_axis_def
                comma_crt_all_four nth_Cons'}) 1)
        in concrete OF [admitted] end
      fun exact_at r start masks =
        let val {action,chart_actions} = issue masks start
        in (at_phase r action,chart_actions) end

      val left_masks = [10,4,127,1]
      val right_masks = [5,1,127,2]
      val {phase=segment_phase,move=segment_move,...} =
        Comma_CRT_Source_Read.source ctxt prepared
      val segments = Comma_CRT_Source_Read.make_near_segment ctxt segment_phase segment_move
      val charged = Unsynchronized.ref 0
      fun charge_segment () = charged := !charged + 1
      val start = Comma_CRT_Source_Charts.Entry (1,0,68)
      val near_start = (case segment_move left_masks start of
          Comma_CRT_Source_Read.Step (SOME (near as Comma_CRT_Source_Charts.Near _),_) => near
        | _ => error "Expected a source-issued Near chart")
      val (successor,source_tail) = #issue segments charge_segment near_start
      val first_charge = !charged
      val (again,same_tail) = #issue segments charge_segment near_start
      val _ = if successor = again andalso !charged = first_charge andalso
          Thm.prop_of source_tail aconv Thm.prop_of same_tail andalso
          #segment_reused (#stats segments ()) > 0 then ()
        else error "Source-only Near segment was not shared across clients"
      val before_entry = #stats segments ()
      val _ = (case Exn.capture (#issue segments charge_segment) start of
          Exn.Exn (ERROR _) => () | _ => error "Near segment accepted an Entry source")
      val _ = (case Exn.capture (#issue segments charge_segment)
          (Comma_CRT_Source_Charts.Near (1,1,1)) of
          Exn.Exn (ERROR _) => () | _ => error "Near segment accepted a foreign source shift")
      val after_entry = #stats segments ()
      val _ = if #segment_issued before_entry = #segment_issued after_entry then ()
        else error "A refused Entry or foreign source published a segment"
      val following = Envir.beta_norm (@{term "\<lambda>r::nat. (r+1) mod 924"} $ phase)
      val root = @{term Comma_Decade} $ phase $ nat 68
      val receiver = @{term Comma_Decade} $ following $ nat 90
      fun guarded_control offset r masks expected =
        let
          val {action,chart_actions} = issue masks (Comma_CRT_Source_Charts.Entry (1,0,offset))
          val exact = @{thm comma_crt_chart_readout} OF [bind_phase r action]
          val state = @{term Comma_Decade} $ r $ nat offset
          val readout = HOLogic.mk_Trueprop (HOLogic.mk_eq
            (@{term comma_decade_control} $ state,expected))
          val control_fact = Goal.prove ctxt ["crt_phase"] [hd (Thm.prems_of exact)] readout
            (fn {context,prems} =>
              resolve_tac context [@{thm trans} OF [exact OF prems]] 1 THEN
              simp_tac (context |> Simplifier.add_simps @{thms comma_decade_root_admitted_def}) 1)
        in (control_fact,chart_actions) end
      val (cross_guard,first) = guarded_control 68 phase left_masks
        (@{term Comma_Decade_Continue} $ receiver)
      val (stop_guard,second) = guarded_control 90 following right_masks
        (@{term Comma_Decade_Fork} $ nat 4 $ nat 0)
      val source_crossing = bind_phase phase cross_guard
      val receiver_stop = bind_phase phase stop_guard
      val original = hd (Thm.prems_of source_crossing)
      val arriving = hd (Thm.prems_of receiver_stop)
      val clock = @{term comma_summary_clock_of} $
        Envir.beta_norm (@{term "\<lambda>r::nat. r mod 924"} $ phase)
      val transport = Drule.infer_instantiate ctxt
        (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t))
          [("c",clock),("here",Comma_CRT_Guarded_Cofactor.guard left_masks),
           ("receiving",Comma_CRT_Guarded_Cofactor.guard right_masks)])
        @{thm comma_crt_next_box}
      val rotated = Goal.prove ctxt ["crt_phase"] [original] (Thm.concl_of transport)
        (fn {context,prems} =>
          let
            val scalar = context |> Simplifier.add_simps @{thms comma_crt_all_four
              list.set nth_Cons' fst_conv snd_conv}
          in
            resolve_tac context [transport] 1 THEN resolve_tac context prems 1 THEN
            simp_tac scalar 1 THEN auto_tac scalar
          end)
      val received = Goal.prove ctxt ["crt_phase"] [original] arriving (fn {context,prems} =>
        let
          val normalize = put_simpset HOL_basic_ss context |> Simplifier.add_simps
            @{thms comma_summary_clock_next_exact comma_summary_clock_924 mod_add_left_eq}
          val known = Simplifier.simplify normalize (bind_phase phase rotated OF prems)
        in SOLVED' (simp_tac (normalize |> Simplifier.add_simps [known])) 1 end)
      val exact = HOLogic.mk_Trueprop (@{term comma_decade_exact_summary} $ root $ nat 1 $
        (@{term Comma_Terminal_Fork} $ nat 4))
      val guarded_summary = Goal.prove ctxt ["crt_phase"] [original] exact (fn {context,prems} =>
        let
          val next_guard = bind_phase phase received OF prems
          val next_result = @{thm comma_decade_exact_summary.fork} OF [receiver_stop OF [next_guard]]
          val first_result = @{thm comma_decade_exact_summary.crossing} OF
            [source_crossing OF prems,next_result]
          val arithmetic = put_simpset HOL_basic_ss context |>
            Simplifier.add_simps (@{thms One_nat_def} @ [first_result])
        in SOLVED' (simp_tac arithmetic) 1 end)
      val cross = at_phase 11 cross_guard
      val stop = at_phase 11 stop_guard
      val summary = at_phase 11 guarded_summary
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
      val _ = if #near_issued source_work = 0 andalso #segment_issued source_work = 0 andalso
          #near_reused source_work + #segment_reused source_work > 0 then ()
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
      val boundary = #boundary (Comma_CRT_Source_Partition.prepare reader_ctxt prepared graph)
      val zero = Comma_CRT_Source_Partition.Zero
      val north = Comma_CRT_Source_Partition.North
      val physical_guard = [4,2,8,1024]
      val {proof=boundary_fact,...} = boundary 250 2 physical_guard zero 2
      val boundary_proof = Assumption.export reader_ctxt ctxt boundary_fact
      val _ = refuse_partition (fn () => boundary 250 0 physical_guard zero 2)
      val _ = refuse_partition (fn () => boundary 250 2 physical_guard north 2)
      val _ = refuse_partition (fn () => boundary 250 2 physical_guard zero 1)
      (* The sixteen declared identities are proposals; only the selected
         source-issued head obtains a guarded equality. *)
      val heads = maps (fn kind => map (fn digit => (kind,digit)) (2 upto 9)) ["N","Z"]
      fun head_chart (kind,digit) = if kind = "N" then
          Items [String "near",Number (digit-1),Number 0,Number 1]
        else Items [String "entry",Number digit,Number 0,Number 0]
      fun proposed_reader (kind,digit) = Items
        [String kind,Number digit,head_chart (kind,digit),Number 0,Number 0]
      fun proposed_binding wrong (kind,digit) =
        let val source = head_chart (kind,digit)
            val id = if wrong andalso kind = "Z" andalso digit = 2 then 0 else 2
        in if kind = "N" then Items
            [String "near",source,Number id,Number 0,Items [String "stop",Number 0]]
          else Items [String "entry",source,Number id,Number 1,Number 0,Items []] end
      fun document wrong readers = Object (Symtab.make
        [("schema",String "comma-crt-boundary-future-proposal-v1"),
         ("domains",Items (map Number [4,3,7,11])),
         ("nodes",Items []),("classes",Items []),
         ("readers",Items readers),
         ("source_control",Object (Symtab.make
          [("schema",String "comma-crt-source-control-dag-v1"),
           ("domains",Items (map Number [4,3,7,11])),("nodes",Items declarations),
           ("roots",Items []),("bindings",Items (map (proposed_binding wrong) heads))]))])
      val readers = map proposed_reader heads
      val proposal = document false readers
      val adapted = Comma_CRT_Boundary_Head_Adapter.prepare ctxt prepared 3 proposal
      val _ = if length (#heads adapted) = 16 then () else error "Boundary head coverage changed"
      val bound = #issue adapted 250 physical_guard zero 2
      val bound_proof = Assumption.export (#context adapted) ctxt (#proof bound)
      val _ = if #digit (#head bound) = 2 andalso #side (#head bound) = zero then ()
        else error "Boundary adapter returned the wrong physical source"
      val _ = refuse_partition (fn () => #issue adapted 250 physical_guard north 2)
      val _ = refuse_partition (fn () => #issue adapted 250 [0,2,8,1024] zero 2)
      val wrong_label = Comma_CRT_Boundary_Head_Adapter.prepare ctxt prepared 3 (document true readers)
      val _ = refuse_partition (fn () => #issue wrong_label 250 physical_guard zero 2)
      val _ = refuse_partition (fn () => Comma_CRT_Boundary_Head_Adapter.prepare ctxt prepared 3
        (document false (tl readers @ [hd readers])))
      val source_proofs = [initial,cross,stop,summary,guarded_summary,observed,
        partition,narrow,other_root,source_tail,same_tail,boundary_proof,bound_proof]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
        "Exact source-derived first crossing and ordered terminal" source_proofs
      val _ = (case Exn.capture (issue [15,7,127,2047]) (Comma_CRT_Source_Charts.Entry (1,0,68)) of
        Exn.Exn (ERROR _) => ()
        | _ => error "A multivalued source guard issued one Entry destination")
    in writeln ("Verified exact source summary over " ^ Int.toString (entry+first+second) ^
      " ordered chart actions"); source_proofs end

in
  #2 (Local_Theory.note ((Binding.name "comma_crt_source_boundary_actions", []),
    checked_first_crossing (Local_Theory.target_of lthy)) lthy)
end
