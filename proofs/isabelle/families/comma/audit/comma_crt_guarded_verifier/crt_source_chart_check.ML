(* Check the source arithmetic named by proposal records. These local receipts
   authenticate actions on a chart; the guard graph still has to link them. *)
structure Comma_CRT_Source_Charts =
struct
  open Comma_CRT_Proposals

  datatype chart = Entry of int * int * int | Near of int * int * int
  datatype continuation = Next of chart | Stop of int
  datatype action = Entry_Action of int * (int * chart) list | Near_Action of continuation | Cross_Action of int
  type local_result =
    {observation: node, selector: node option, action: action, equations: thm list}

  fun chart (Items [String tag, Number sector, Number shift, Number coordinate]) =
      if sector < 1 orelse sector > 9 orelse shift > 1 then
        error "CRT proposal chart is outside the one-decade source"
      else
        (case tag of
          "entry" => if coordinate <= 98 then Entry (sector,shift,coordinate)
            else error "CRT Entry offset is outside the physical chart"
        | "near" => if 0 < coordinate andalso coordinate <= 540 then Near (sector,shift,coordinate)
            else error "CRT Near headroom is outside the physical chart"
        | _ => error "CRT proposal names an unknown chart")
    | chart _ = error "Malformed CRT source chart"

  fun chart_term (Entry (sector,shift,coordinate)) =
        @{term Comma_Entry} $ nat sector $ nat shift $ nat coordinate
    | chart_term (Near (sector,shift,coordinate)) =
        @{term Comma_Near} $ nat sector $ nat shift $ nat coordinate

  fun load ctxt ({nodes,bindings,...}: proposal) =
    let
      val arithmetic = Comma_Entry_Arithmetic.signed_context ctxt
        |> Simplifier.add_simps
          @{thms comma_weighted_step_def comma_weighted_step_with_headroom_def
            comma_finite_period_def comma_offset_representative_def
            comma_offset_orbit_def comma_offset_representatives_def comma_digit_orbit_sum_def
            gcd_nat.simps nth_Cons' Let_def power2_eq_square comma_crt_near_increment_def
            comma_finite_position.case}
      val (certify,_) = Comma_Entry_Arithmetic.make_certifier ctxt
      fun eq lhs rhs =
        let val proposition = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs)) in
          certify (Goal.prove ctxt [] [] proposition (fn _ => simp_tac arithmetic 1))
        end
      fun observed id expected =
        let val node: node = get nodes id in
          if #kind node = expected then node else error "CRT source binding output has a foreign type"
        end

      fun continuation increment (Items [String "next",target]) = Next (chart target)
        | continuation 0 (Items [String "stop",Number 0]) = Stop 0
        | continuation 0 (Items [String "stop",Number fork]) =
            if 2 <= fork andalso fork <= 9 then Stop fork
            else error "CRT physical fork label is invalid"
        | continuation _ _ = error "CRT Near successor has an invalid physical increment"

      fun weighted position (Stop 0) = @{term Comma_WLandmine} $ position $ nat 0
        | weighted position (Stop fork) = @{term Comma_WFork} $ position $ nat fork $ nat 0
        | weighted _ (Next target) =
            @{term Comma_WNext} $ chart_term target $ @{term "Comma_Chart_Weight 0 0 1 1"}

      fun entry source (Entry (sector,0,coordinate)) id displacement selector arms =
            let
              val _ = if displacement > 0 andalso not (null arms) then ()
                else error "CRT Entry has zero displacement or no arms"
              val period = @{term comma_finite_period} $ nat sector $ nat (coordinate mod 10)
              val equation = eq period (nat displacement)
              fun arm (Items [Number residue,target]) =
                    if residue < displacement andalso
                       (case chart target of Near (next,0,_) => next = sector | _ => false)
                    then (residue,chart target) else error "CRT Entry selector arm does not remain in its source sector"
                | arm _ = error "Malformed CRT Entry residue arm"
              val targets = map arm arms
              val _ = if length (distinct (op =) (map fst targets)) = length targets then ()
                else error "CRT Entry repeats a selected residue"
            in (source,{observation=observed id Control,
              selector=SOME (observed selector Selector),action=Entry_Action (displacement,targets),equations=[equation]}: local_result) end
        | entry _ _ _ _ _ _ = error "CRT Entry record does not start in the source decade"

      fun near source (Near (sector,0,headroom)) id increment outcome =
            let
              val successor = continuation increment outcome
              val equation = eq (@{term comma_weighted_step} $ nat 0 $ source)
                (weighted source successor)
              val amount = eq (@{term comma_crt_near_increment} $ nat sector $ nat headroom)
                (nat increment)
            in (source,{observation=observed id Control,selector=NONE,action=Near_Action successor,equations=[equation,amount]}: local_result) end
        | near _ _ _ _ _ = error "CRT Near record does not lie in the source decade"

      fun cross source (Entry (1,1,offset)) id receiving =
            let
              val equation = eq (@{term comma_offset_representative} $ nat offset) (nat receiving)
            in (source,{observation=observed id Control,selector=NONE,action=Cross_Action receiving,equations=[equation]}: local_result) end
        | cross _ _ _ _ = error "CRT Cross is not a next-decade Entry"

      fun bind (Items [String "entry", record, Number id, Number period, Number selector, Items arms]) =
            let val source = chart record in entry (chart_term source) source id period selector arms end
        | bind (Items [String "near", record, Number id, Number increment, outcome]) =
            let val source = chart record in near (chart_term source) source id increment outcome end
        | bind (Items [String "cross", record, Number id, Number offset]) =
            let val source = chart record in cross (chart_term source) source id offset end
        | bind _ = error "Malformed CRT source binding"
    in fold (Termtab.update_new o bind) bindings Termtab.empty end

  (* These are exact graph edges, independent of any digest or occurrence.
     A Near move must agree with the successor from the checked source action;
     Stop and Cross must preserve the full typed output. Entry is checked by
     its separate selector guard. *)
  fun link_local ctxt ({roots,...}: proposal) rows =
    let
      fun find source =
        (case Termtab.lookup rows (chart_term source) of SOME record => record
          | NONE => error "Missing source-bound CRT receiving chart")
      fun expect_read (observed: node) expected =
        let
          val actual = #read observed
          val wanted = Thm.cterm_of ctxt expected
          val _ = if Thm.term_of actual aconv Thm.term_of wanted then ()
            else error "CRT chart projection does not match its ordered successor"
        in Thm.reflexive actual end
      fun constant observed payload =
        let
          val read = #read (observed: node)
          val (sourceT,outT) = Term.dest_funT (Thm.typ_of_cterm read)
          val some = Const (@{const_name Some}, fastype_of payload --> outT)
        in expect_read observed (Abs ("clock",sourceT,some $ payload)) end
      fun linked (_, {action,observation,...}: local_result) =
        (case action of
          Entry_Action _ => NONE
        | Near_Action (Next chart) =>
            SOME (expect_read observation (Thm.term_of (#read (#observation (find chart)))))
        | Near_Action (Stop label) =>
            SOME (constant observation (@{term Comma_Summary_Stop} $ terminal label))
        | Cross_Action receiving =>
            let
              val _ = ignore (find (Entry (1,0,receiving)))
            in SOME (constant observation (@{term Comma_Summary_Cross} $ nat receiving)) end)
      fun root (offset,node) =
        expect_read node (Thm.term_of (#read (#observation (find (Entry (1,0,offset))))))
      val representatives = HOLogic.mk_list @{typ nat} (map (nat o fst) roots)
      val complete = HOLogic.mk_Trueprop (HOLogic.mk_eq
        (representatives, @{term comma_offset_representatives}))
      val coverage = Goal.prove ctxt [] [] complete (fn {context,...} =>
        simp_tac (context |> Simplifier.add_simps @{thms comma_offset_representatives_def}) 1)
    in coverage :: (map_filter linked (Termtab.dest rows) @ map root roots) end

end
