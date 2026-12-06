(* Prove the selected local residue on the exact source rectangle.
   Mod-4 parity classes use one certified branch in the applicable orders. *)
structure Comma_CRT_Entry_Guard =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor

  fun relevant 1 = []
    | relevant 2 = [0]
    | relevant 3 = [1]
    | relevant 6 = [0,1]
    | relevant 22 = [0,3]
    | relevant 28 = [0,2]
    | relevant _ = error "Unsupported Entry selector period"

  fun bits domain mask =
    let
      val _ = Cofactor.residues domain mask
      val m = IntInf.fromInt mask
      fun bit i = IntInf.<< (1,Word.fromInt i)
    in filter (fn i => IntInf.andb (m,bit i) <> 0) (0 upto (domain - 1)) end

  fun one i = IntInf.toInt (IntInf.<< (1,Word.fromInt i))
  fun replace axis x xs = map_index (fn (i,v) => if i = axis then x else v) xs

  (* `period` and `p` are source-issued inputs, not authority. The closed
     arithmetic goal below proves their exact relation before any join. *)
  type prepared = {cycle_lengths: thm list, periods: thm list,
    short_periods: thm list, powers: thm list}
  val prepare = Comma_Entry_Arithmetic.build

  fun issued_orders (prepared: prepared) =
    map (fn fact =>
      let
        fun number ct = snd (HOLogic.dest_number (Thm.term_of ct))
        val (_,modulus) = Thm.dest_comb (Thm.lhs_of fact)
      in (number modulus,number (Thm.rhs_of fact)) end) (#short_periods prepared)

  fun power_context ctxt powers =
    ctxt |> fold Simplifier.del_simp @{thms eval_mod_exp eval_mod_exp_aux}
      |> Simplifier.add_simps (powers @ @{thms comma_crt_entry_selector_def
        comma_short_period_def comma_cyclotomic_phase_def comma_crt_record_axes
        comma_crt_axis_def})

  fun anchor masks =
    let
      val _ = Cofactor.guard masks
      val coordinates = map2 (fn domain => fn mask => nat (hd (bits domain mask))) domains masks
    in HOLogic.mk_tuple coordinates end

  fun closed_read ctxt powers displacement masks =
    let
      val t = @{term comma_crt_entry_selector} $ nat displacement $
        (@{term comma_crt_clock_record} $ anchor masks) $ nat 0
      val eq = Simplifier.rewrite (power_context ctxt powers) (Thm.cterm_of ctxt t)
    in snd (HOLogic.dest_number (Thm.term_of (Thm.rhs_of eq))) end

  fun parity_port period axis = axis = 0 andalso member (op =) [2,6,22] period

  fun port_parts period axis mask =
    if parity_port period axis then map_filter (fn lane =>
      let val common = Comma_CRT_Summary_Compare.overlap mask lane
      in if common = 0 then NONE else SOME common end) [5,10]
    else map one (bits (nth domains axis) mask)

  fun first_split period masks =
    get_first (fn axis =>
      let val parts = port_parts period axis (nth masks axis)
      in if length parts > 1 then SOME (axis,parts) else NONE end) (relevant period)

  (* The local selector sees a parity port for orders 2, 6 and 22.
     Keep the actual rectangle for transport to the requesting source. *)
  fun selector_scope period masks =
    let
      val relevant_axes = relevant period
      fun scope (axis,mask) =
        if not (member (op =) relevant_axes axis) then one (nth domains axis) - 1
        else if parity_port period axis then
          (case filter (fn lane => Comma_CRT_Summary_Compare.overlap mask lane = mask) [5,10] of
            [lane] => lane
          | _ => error "Entry selector parity is not fixed by its source guard")
        else mask
    in map_index scope masks end

  fun issue ctxt (prepared: prepared) p period masks expected =
    let
      val axes = relevant period
      val _ = if p > 0 andalso expected >= 0 andalso expected < p then ()
        else error "Entry selector source or residue is outside its domain"
      val _ = Cofactor.guard masks
      val parts = port_parts period
      val leaf_count = fold (fn axis => fn n => n * length (parts axis (nth masks axis))) axes 1
      val _ = if leaf_count <= period then ()
        else error "Entry selector cover exceeds its exact local period"
      val clock = Free ("crt_clock",clockT)
      val source = nat p
      val select = @{term comma_crt_entry_selector} $ source $
        (@{term comma_crt_clock_record} $ clock) $ nat 0
      val property = lambda clock (HOLogic.mk_eq (select,nat expected))
      val arithmetic = Comma_Entry_Arithmetic.signed_context ctxt |>
        Simplifier.add_simps @{thms comma_short_period_def comma_crt_selector_agrees_def
          comma_crt_clock_record_def comma_crt_selector_clock_axes comma_crt_entry_selector_def
          comma_cyclotomic_phase_def comma_crt_axis_def comma_crt_box_def
          comma_crt_all_four nth_Cons' list.set insert_iff empty_iff Let_def}
      val _ = Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop (HOLogic.mk_eq (@{term comma_short_period} $ source,nat period)))
        (fn {context,...} => SOLVED' (simp_tac (context |>
          Simplifier.add_simps @{thms comma_short_period_def})) 1)
      fun leaf current =
        let
          val sample_clock = anchor current
          val anchor_read = @{term comma_crt_entry_selector} $ source $
            (@{term comma_crt_clock_record} $ sample_clock) $ nat 0
          val inputs = [("P",source),("c",clock),("d",sample_clock),("shift",nat 0)]
          val congruence = Drule.infer_instantiate ctxt
            (map (fn (name,t) => ((name,0),Thm.cterm_of ctxt t)) inputs)
            @{thm comma_crt_tuple_selector_projected_cong}
          val trans = Drule.infer_instantiate ctxt
            [(("y",0),Thm.cterm_of ctxt anchor_read)] @{thm trans}
          val condition = HOLogic.mk_Trueprop (HOLogic.mk_mem
            (clock,@{term comma_crt_box} $ Cofactor.guard current))
          val result = HOLogic.mk_Trueprop (Envir.beta_norm (property $ clock))
          fun coordinate axis =
            let
              val sample = hd (bits (nth domains axis) (nth current axis))
              val (observe,value) = if parity_port period axis then
                  (@{term "\<lambda>v :: nat. v mod 2"},sample mod 2)
                else (@{term "id :: nat \<Rightarrow> nat"},sample)
              val guard = Cofactor.guard current
              val bind = [("c",clock),("masks",guard),("i",nat axis),
                ("observe",observe),("value",nat value)]
              val observe_rule = Drule.infer_instantiate ctxt
                (map (fn (name,t) => ((name,0),Thm.cterm_of ctxt t)) bind)
                @{thm comma_crt_guarded_observation}
              val claim = Thm.concl_of observe_rule
            in Goal.prove ctxt ["crt_clock"] [condition] claim (fn {context,prems} =>
                let val scalar = context |> Simplifier.add_simps @{thms nth_Cons'}
                in resolve_tac context [observe_rule] 1 THEN
                  resolve_tac context prems 1 THEN simp_tac scalar 1 THEN simp_tac scalar 1
                end) end
          val facts = map coordinate axes
          fun anchor_coordinate axis =
            let
              val value = hd (bits (nth domains axis) (nth current axis))
              val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq
                (@{term comma_crt_axis} $ sample_clock $ nat axis,nat value))
            in Goal.prove ctxt [] [] goal (fn {context,...} =>
              simp_tac (context |> Simplifier.add_simps @{thms comma_crt_axis_def}) 1) end
          val anchor_facts = map anchor_coordinate axes
        in Goal.prove ctxt ["crt_clock"] [condition] result (fn {context,prems} =>
          let
            fun checkpoint label tactic state =
              (case Seq.pull (tactic state) of
                SOME (first,rest) => Seq.cons first rest
              | NONE => error ("CRT Entry failed to check " ^ label ^ ": " ^
                  Syntax.string_of_term context (Thm.term_of (Thm.cprem_of state 1))))
            fun simplify_guard rules i state =
              (case Seq.pull (simp_tac rules i state) of
                SOME (result,_) =>
                  if Thm.nprems_of result < Thm.nprems_of state then Seq.single result
                  else error ("CRT unresolved source guard: " ^
                    Syntax.string_of_term context (Thm.term_of (Thm.cprem_of result i)))
              | NONE => Seq.empty)
            val numerals = put_simpset HOL_basic_ss context |>
              Simplifier.add_simps @{thms One_nat_def id_apply}
            val coordinates = map (Simplifier.full_simplify numerals)
              (@{thms comma_crt_selector_clock_axes} @ anchor_facts @
                map (fn fact => fact OF prems) facts)
            val selectors = context |> Simplifier.add_simps
              (@{thms comma_short_period_def comma_crt_selector_agrees_def} @ coordinates)
            val power = power_context context (#powers prepared)
          in
            checkpoint "the chosen representative" (resolve_tac context [trans] 1) THEN
            checkpoint "the source selector congruence" (resolve_tac context [congruence] 1) THEN
            checkpoint "the local order" (SOLVED' (simp_tac arithmetic) 1) THEN
            checkpoint "the relevant coordinate guards"
              (simplify_guard selectors 1) THEN
            checkpoint "the closed power residue" (SOLVED' (simp_tac power) 1)
          end)
        end
      fun recurse current [] = leaf current
        | recurse current (axis::rest) =
            (case parts axis (nth current axis) of
              [_] => recurse current rest
            | choices => Cofactor.join ctxt current axis
                (map (fn mask => (mask,recurse (replace axis mask current) rest)) choices) property)
      (* In particular, a false period fails in each closed leaf's kernel
         arithmetic goal; `period` only selects a proposed partition. *)
    in recurse masks axes end
end
