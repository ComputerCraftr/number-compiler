(* Consume the checked source read and both existing ordered class ports. *)
structure Comma_CRT_Physical_Fork_Ports =
struct
  open Comma_CRT_Proposals
  structure Head = Comma_CRT_Boundary_Head_Adapter
  structure Source = Comma_CRT_Source_Partition
  structure Compare = Comma_CRT_Summary_Compare
  structure Cofactor = Comma_CRT_Guarded_Cofactor

  fun issue ctxt =
    let
      val thy = Proof_Context.theory_of ctxt
      val {graph,heads} = Comma_CRT_Future_Head_Registry.require thy
      val root = (case find_first (fn ({side,digit,...}: Head.head) =>
          side = Source.North andalso digit = 3) heads of
        SOME head => #control head | NONE => error "Missing checked north-three head")
      val source = the_single (Comma_CRT_Physical_Head_Readout.issue ctxt [(Source.North,3)])
      val stop = materialize ctxt 1 [Items [String "stop",Number 5]]
      val work = Unsynchronized.ref 0
      fun reserve () = if !work < 250 then work := !work + 1
        else error "Physical fork proof exceeded its reader budget"
      val control: Compare.reader = {arena=graph,id=root,receiving=false}
      val expected: Compare.reader = {arena=stop,id=0,receiving=false}
      val port_facts = @{thms comma_crt_ordered_real_future_slots}
      val _ = if length port_facts = 8 then () else error "Incomplete fork receiver fixture"
      val scalar = ctxt |> Simplifier.add_simps @{thms comma_summary_clock_of_def comma_crt_box_def
        comma_crt_all_four comma_crt_axis_def nth_Cons'}
      fun instantiate entries theorem = Drule.infer_instantiate ctxt
        (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) entries) theorem
      fun exact label simp_context proposition =
        Goal.prove ctxt [] [] (HOLogic.mk_Trueprop proposition) (fn _ =>
          simp_tac simp_context 1 THEN (fn st =>
            if Thm.nprems_of st = 0 then Seq.single st
            else error (label ^ ": " ^ Syntax.string_of_term ctxt (Thm.term_of (Thm.cprem_of st 1)))))
      fun equal_sides fact = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
      fun state kind digit phase =
        HOLogic.mk_prod (kind,HOLogic.mk_prod (nat digit,nat phase))
      fun one (phase,masks,offset) =
        let
          val p = nat phase
          val clock = @{term comma_summary_clock_of} $ p
          val inside = exact "physical fork guard" scalar
            (HOLogic.mk_mem (clock,@{term comma_crt_box} $ Cofactor.guard masks))
          val physical = instantiate [("crt_phase",p)] source
            |> Simplifier.simplify (put_simpset HOL_basic_ss ctxt |>
              Simplifier.add_simps @{thms comma_summary_clock_924})
          val observed = #proof (Compare.compare_counted reserve ctxt masks I control expected)
          val direct = instantiate [("crt_clock",clock)] observed OF [inside]
          val read = @{thm trans} OF [physical RS @{thm sym},direct]
          val q = state @{term Comma_N} 3 phase
          val valid = exact "physical fork source" (ctxt |> Simplifier.add_simps
            @{thms comma_boundary_valid_def}) (@{term comma_boundary_valid} $ q)
          val projected = read RS @{thm option.inject[THEN iffD1]}
          fun fork_action theorem =
            let
              val rule = instantiate [("q",q),("digit",nat 5)] theorem
              val projection_premise = nth (Thm.prems_of rule) 1
              val bound = Goal.prove ctxt [] [] projection_premise (fn {context,...} =>
                SOLVED' (simp_tac (put_simpset HOL_basic_ss context |>
                  Simplifier.add_simps [@{thm snd_conv},projected])) 1)
            in rule OF [valid,bound] end
          val (macro,children) = apply2 fork_action
            (@{thm comma_crt_immediate_fork_action(1)},@{thm comma_crt_immediate_fork_action(2)})
          fun port n =
            let
              val scenario = instantiate [("crt_clock",clock)] (nth port_facts n)
              val shifted = scenario OF [inside]
              val result = Simplifier.simplify (put_simpset HOL_basic_ss ctxt |>
                Simplifier.add_simps @{thms comma_crt_unshifted_physical_read}) shifted
              val application = fst (equal_sides result)
              val _ = if Term.aconv (snd (Term.dest_comb application),clock) then ()
                else error "Ordered fork receiver did not specialize to the physical clock"
            in result end
          val north = port (offset + 2)
          val zero = port (offset + 3)
          val (north_fn,_) = Term.dest_comb (fst (equal_sides north))
          val (zero_fn,_) = Term.dest_comb (fst (equal_sides zero))
          val n = snd (equal_sides north)
          val z = snd (equal_sides zero)
          val children_exact = Simplifier.simplify (put_simpset HOL_basic_ss ctxt |>
            Simplifier.add_simp @{thm snd_conv}) children
          val ordered = instantiate [("q",q),("a",nat 5),("p",p),
            ("north",north_fn),("zero",zero_fn),("n",n),("z",z)]
            @{thm comma_crt_physical_fork_ordered_image}
          val matches = ordered OF [children_exact,north,zero]
          val distinct = exact "distinct physical fork slots" ctxt (HOLogic.mk_not (HOLogic.mk_eq (n,z)))
          val refusal = instantiate [("ordered_results",fst (equal_sides matches)),("n",n),("z",z)]
            @{thm comma_crt_physical_fork_refuses_swapped_image}
          val refused_swap = refusal OF [matches,distinct]
        in ([macro,children,matches,refused_swap],[projected,port (offset + 1),north,zero]) end
      val pairs = map one [(10,[4,2,8,1024],0),(25,[2,2,16,8],4)]
    in (maps fst pairs,maps snd pairs) end
end
