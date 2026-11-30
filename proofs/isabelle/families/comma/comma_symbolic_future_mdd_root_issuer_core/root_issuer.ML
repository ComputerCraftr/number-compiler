(* Proof-producing, demand-driven MDD root issuer. This is an experimental
   compiler: only its closed kernel theorem is a certificate. *)
structure Comma_MDD_Root_Receipt_Cache =
struct
  type entry = term * thm
  val stored = Synchronized.var "comma_mdd_root_receipts"
    (Termtab.empty : entry Inttab.table Termtab.table)
  fun get table index =
    (case Termtab.lookup (Synchronized.value stored) table of
      NONE => NONE | SOME entries => Inttab.lookup entries index)
  fun put table index entry = Synchronized.change stored (fn tables =>
    let val entries = the_default Inttab.empty (Termtab.lookup tables table)
    in Termtab.update (table,Inttab.update (index,entry) entries) tables end)
end

structure Comma_MDD_Root_Issuer =
struct
  fun make_profiled ctxt session root parent =
    let
      val (table,size,lookup) =
        (case !Comma_M204_Table_Lookup.state of SOME data => data
        | NONE => error "M204 candidate node ledger unavailable")
      val _ = if table aconv @{term comma_m204_candidate_nodes} andalso
        Thm.prop_of size aconv @{prop "length comma_m204_candidate_nodes = 6202"}
        then () else error "M204 root issuer has the wrong table"
      val seeds = Vector.fromList (Comma_Future_M204_Candidate_Data.classes_seeds ())
      val direct_masks = Comma_MDD_Sparse_Parent_Issuer.make ctxt
      val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val full_theorem = #guard guards 1 0 0
      val full = Thm.term_of (Thm.rhs_of full_theorem)
      val natT = @{typ nat}
      val nat = HOLogic.mk_number natT
      val rowT = HOLogic.mk_prodT (natT,natT)
      val childT = HOLogic.mk_prodT (natT,HOLogic.listT rowT)
      val nth_node = @{term "(!) :: nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat comma_crt_mdd_node"}
      fun equation index = Comma_Selected_List_Conversion.validate_equation
        (nth_node $ table $ nat index) (lookup index)
      fun number t = (case try HOLogic.dest_number t of SOME (typ,n) =>
        if typ = natT andalso n >= 0 then n else error "Invalid natural output"
        | NONE => error "Nonliteral natural output")
      fun dest_rows rows = map (fn entry =>
        let val (cid,bits) = HOLogic.dest_prod entry in (number cid,bits) end)
        (HOLogic.dest_list rows)
      fun make_rows values = HOLogic.mk_list rowT
        (map (fn (cid,bits) => HOLogic.mk_prod (nat cid,bits)) values)
      val phase_member = @{term comma_phase_member}
      val sparse_lookup = @{term comma_mdd_sparse_mask_lookup}
      val eval = @{term "comma_crt_mdd_eval_phase :: nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option"} $ @{term "[3,4,7,11] :: nat list"} $ table
      val some = @{term "Some :: nat \<Rightarrow> nat option"}
      val less = @{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"}
      fun target index rows =
        let
          val cid = Bound 1
          val phase = Bound 0
          val bit = phase_member $ (sparse_lookup $ rows $ cid) $ phase
          val condition = HOLogic.mk_conj (less $ phase $ nat 924,
            HOLogic.mk_eq (eval $ phase $ nat index, some $ cid))
        in HOLogic.mk_Trueprop (HOLogic.mk_all ("cid",natT,
          HOLogic.mk_all ("phase",natT,HOLogic.mk_eq (bit,condition)))) end
      val issued = Unsynchronized.ref 0
      val base = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        [size, @{thm comma_m204_candidate_table_indexed_wellformed}]
      fun leaf index label =
        let
          val rows = make_rows [(label,full)]
          val context = base |> Simplifier.add_simps
            ([equation index, Thm.symmetric full_theorem] @
              @{thms comma_mdd_sparse_mask_lookup.simps comma_phase_class_member comma_phase_member_zero
                comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def comma_crt_mdd_eval_raw.simps
                comma_crt_mdd_node.case})
          val exact = Goal.prove ctxt [] [] (target index rows)
            (fn _ => auto_tac context)
        in (rows,exact) end
      fun branch index axis children =
        let
          fun detail stage work = Comma_Proof_Profile.detail_scope session "future" root parent
            ("branch-" ^ Int.toString index ^ "-" ^ stage) (fn _ => work ())
          val unique = distinct (op =) children
          val child_results = map (fn child => (child,issue child)) unique
          val child_rows = map (fn (child,(rows,_)) => (child,dest_rows rows)) child_results
          val labels = sort_distinct int_ord (maps (map fst o snd) child_rows)
          val period = nth [3,4,7,11] axis
          val literal_eq = Comma_Proof_Profile.detail_scope session "future" root parent
            ("branch-" ^ Int.toString index ^ "-literal-conversion") (fn literal_parent =>
            if axis < 2 then
              Comma_MDD_Vector_Parent.issue_profiled ctxt session root literal_parent
                {period=period,children=children,labels=labels,child_rows=child_rows}
            else
              #issue direct_masks {period=period,children=children,labels=labels,child_rows=child_rows})
          val rows = Thm.term_of (Thm.rhs_of literal_eq)
          val child_table = HOLogic.mk_list childT (map (fn (child,(rows,_)) =>
            HOLogic.mk_prod (nat child,rows)) child_results)
          val context = base |> Simplifier.add_simps
            ([equation index] @ map (#2 o #2) child_results @
              @{thms comma_mdd_child_rows_lookup.simps comma_mdd_sparse_mask_lookup.simps
                sorted_wrt.simps list.set list.size image_empty image_insert
                insert_iff empty_iff ball_simps})
          val goal = target index rows
          val child_terms = HOLogic.mk_list natT (map nat children)
          val label_terms = HOLogic.mk_list natT (map nat labels)
          val child_function = @{term comma_mdd_child_rows_lookup} $ child_table
          val expected_input = @{term comma_mdd_sparse_parent} $ nat period $
            child_terms $ label_terms $ child_function
          val _ = if Thm.term_of (Thm.lhs_of literal_eq) aconv expected_input then ()
            else error ("MDD branch " ^ Int.toString index ^ " literal input differs from exact request")
          val radices = @{term "[3,4,7,11] :: nat list"}
          val radix_request = @{term "(!) :: nat list \<Rightarrow> nat \<Rightarrow> nat"} $ radices $ nat axis
          val radix_eq = Simplifier.rewrite
            (Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
              @{thms nth_Cons' nth_Cons_0 nth_Cons_Suc}) (Thm.cterm_of ctxt radix_request)
          val _ = if Thm.term_of (Thm.rhs_of radix_eq) aconv nat period then ()
            else error ("MDD branch " ^ Int.toString index ^ " radix selection is not its requested period")
          val specialized = Drule.infer_instantiate ctxt
            [(("radices",0),Thm.cterm_of ctxt radices),
             (("axis",0),Thm.cterm_of ctxt (nat axis)),
             (("node_id",0),Thm.cterm_of ctxt (nat index)),
             (("nodes",0),Thm.cterm_of ctxt table),
             (("children",0),Thm.cterm_of ctxt child_terms),
             (("labels",0),Thm.cterm_of ctxt label_terms),
             (("child_rows",0),Thm.cterm_of ctxt child_function)] @{thm comma_mdd_sparse_parent_exact}
          val parent_rule = Conv.fconv_rule
            (Conv.concl_conv (Thm.nprems_of specialized)
              (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
                Simplifier.add_simps [radix_eq,literal_eq]))) specialized
          val _ = if Thm.nprems_of specialized = 6 andalso Thm.nprems_of parent_rule = 6 andalso
              forall (fn i => Thm.term_of (Thm.cprem_of specialized i) aconv
                Thm.term_of (Thm.cprem_of parent_rule i)) (1 upto 6) then ()
            else error ("MDD branch " ^ Int.toString index ^ " changed parent premises")
          fun step name tactic state =
            (case Seq.pull (tactic state) of
              SOME (result,_) => Seq.single result
            | NONE => error ("MDD branch " ^ Int.toString index ^ " failed at " ^ name))
          fun premise_excerpt state =
            let
              val rendered = XML.content_of (YXML.parse_body
                (Syntax.string_of_term ctxt (Thm.term_of (Thm.cprem_of state 1))))
            in String.substring (rendered, 0, Int.min (1200, String.size rendered)) end
          fun premise name state = detail ("premise-" ^ name) (fn () =>
            let
              val started = Time.now ()
              val before_count = Thm.nprems_of state
              val result = (case Seq.pull (SELECT_GOAL (auto_tac context) 1 state) of
                SOME (next,_) => next
              | NONE => error ("MDD branch " ^ Int.toString index ^ " failed premise " ^ name))
              val elapsed = Time.toMilliseconds (Time.- (Time.now (),started))
              val _ = if index = 4716 orelse elapsed >= 1000 then
                Comma_Proof_Profile.report ("MDD branch " ^ Int.toString index ^ " premise " ^
                  name ^ " elapsed_ms=" ^ LargeInt.toString elapsed) else ()
              val _ = if Thm.nprems_of result = before_count - 1 then () else
                error ("MDD branch " ^ Int.toString index ^ " unresolved premise " ^ name ^ ": " ^
                  premise_excerpt result)
            in Seq.single result end)
          fun child_semantics state = detail "premise-child-semantics" (fn () =>
            let
              val child = Bound 2
              val cid = Bound 1
              val phase = Bound 0
              val body = HOLogic.mk_eq
                (phase_member $ (sparse_lookup $ (child_function $ child) $ cid) $ phase,
                 HOLogic.mk_conj (less $ phase $ nat 924,
                   HOLogic.mk_eq (eval $ phase $ child, some $ cid)))
              val predicate = Abs ("child",natT,
                HOLogic.mk_all ("cid",natT,HOLogic.mk_all ("phase",natT,body)))
              val lookup_context = Comma_Entry_Arithmetic.natural_context ctxt |>
                Simplifier.add_simps @{thms comma_mdd_child_rows_lookup.simps}
              fun certify (child_id,(child_rows,child_exact)) =
                let
                  val request = child_function $ nat child_id
                  val lookup_eq = Simplifier.rewrite lookup_context (Thm.cterm_of ctxt request)
                  val _ = if Thm.term_of (Thm.rhs_of lookup_eq) aconv child_rows then ()
                    else error ("MDD child " ^ Int.toString child_id ^ " lookup changed its rows")
                  val prop = HOLogic.mk_Trueprop (Envir.beta_norm (predicate $ nat child_id))
                  val fact = Goal.prove ctxt [] [] prop (fn _ =>
                    simp_tac (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp lookup_eq) 1 THEN
                    resolve_tac ctxt [child_exact] 1)
                in Comma_CRT_MDD_Proof_Utils.exact_prop ctxt "MDD child dispatch" prop fact end
              val unique_facts = map (fn item as (child_id,_) => (child_id,certify item)) child_results
              fun fact child_id = (case AList.lookup (op =) unique_facts child_id of
                SOME theorem => theorem | NONE => error "MDD child receipt missing")
              val all_children = Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "MDD ordered children"
                predicate (map nat children) (map fact children)
              val dispatch = @{thm comma_mdd_child_receipts_dispatch} OF [all_children]
              val result = (case Seq.pull
                ((resolve_tac ctxt [dispatch] 1 THEN assume_tac ctxt 1) state) of
                  SOME (next,_) => next
                | NONE => error ("MDD branch " ^ Int.toString index ^ " child dispatch failed"))
              val _ = if Thm.nprems_of result = Thm.nprems_of state - 1 then ()
                else error ("MDD branch " ^ Int.toString index ^ " child dispatch incomplete: " ^
                  premise_excerpt result)
            in Seq.single result end)
          fun child_coverage state = detail "premise-child-coverage" (fn () =>
            let
              val checked = Comma_MDD_Coverage_Helper.issue ctxt children child_results labels child_function
              val dispatch = @{thm comma_mdd_child_coverage_dispatch} OF [checked]
              fun apply name tactic current = (case Seq.pull (tactic current) of
                SOME (next,_) => next
              | NONE => error ("MDD child coverage " ^ name ^ " failed: " ^ premise_excerpt current))
              val implication = apply "implication elimination" (resolve_tac ctxt [@{thm mp}] 1) state
              val dispatched = apply "ordered rule resolution" (resolve_tac ctxt [dispatch] 1) implication
              val member = apply "child membership" (assume_tac ctxt 1) dispatched
              val result = apply "class membership" (assume_tac ctxt 1) member
              val _ = if Thm.nprems_of result = Thm.nprems_of state - 1 then ()
                else error ("MDD child coverage incomplete: " ^ premise_excerpt result)
            in Seq.single result end)
          fun finished state =
            if Thm.nprems_of state = 0 then Seq.single state
            else
              error ("MDD branch " ^ Int.toString index ^ " unresolved after premise solver (" ^
                Int.toString (Thm.nprems_of state) ^ " goals): " ^ premise_excerpt state)
          val exact = Goal.prove ctxt [] [] goal (fn _ =>
            step "class introduction" (resolve_tac context [@{thm allI}] 1) THEN
            step "phase introduction" (resolve_tac context [@{thm allI}] 1) THEN
            step "parent theorem resolution" (resolve_tac context [parent_rule] 1) THEN
            premise "wellformed" THEN premise "node-bound" THEN premise "branch-equation" THEN
            premise "sorted-labels" THEN child_coverage THEN
            child_semantics THEN finished)
          val _ = if Term.exists_subterm (fn t => t aconv child_table) (Thm.prop_of literal_eq)
            then () else error "Parent receipt lost its exact child table"
        in (rows,exact) end
      and issue index =
        (case Comma_MDD_Root_Receipt_Cache.get table index of
          SOME (rows,exact) =>
            if Thm.prop_of exact aconv target index rows andalso
                null (Thm.hyps_of exact) andalso Thm.nprems_of exact = 0 andalso
                null (Thm.tpairs_of exact) andalso null (Thm_Deps.all_oracles [exact]) andalso
                not (Thm_Deps.has_skip_proof [exact])
            then (rows,exact) else error "Cached MDD receipt does not match its exact request"
        | NONE =>
          let
            val _ = if 0 <= index andalso index < Vector.length seeds then () else error "MDD index out of range"
            val result = (case Vector.sub (seeds,index) of
              Comma_CRT_MDD_Arena.Seed_Leaf label => leaf index label
            | Comma_CRT_MDD_Arena.Seed_Branch (axis,children) => branch index axis children)
            val (_,exact) = result
            val _ = if null (Thm.hyps_of exact) andalso Thm.nprems_of exact = 0 andalso
              null (Thm.tpairs_of exact) andalso null (Thm_Deps.all_oracles [exact]) andalso
              not (Thm_Deps.has_skip_proof [exact]) then () else error "MDD node certificate is not kernel-clean"
            val _ = Comma_MDD_Root_Receipt_Cache.put table index result
            val _ = issued := !issued + 1
            val _ = if !issued mod 32 = 0 then Comma_Proof_Profile.report
              ("N2 sparse root checked nodes=" ^ Int.toString (!issued)) else ()
          in result end)
      fun publish index = let val (rows,exact) = issue index in {rows=rows,exact=exact} end
    in {issue=publish} end
  fun make ctxt = make_profiled ctxt "Comma_Symbolic_Future_MDD_Root_Issuer" NONE NONE
end
