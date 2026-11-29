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
  fun make ctxt =
    let
      val (table,size,lookup) =
        (case !Comma_M204_Table_Lookup.state of SOME data => data
        | NONE => error "M204 candidate node ledger unavailable")
      val _ = if table aconv @{term comma_m204_candidate_nodes} andalso
        Thm.prop_of size aconv @{prop "length comma_m204_candidate_nodes = 6202"}
        then () else error "M204 root issuer has the wrong table"
      val seeds = Vector.fromList (Comma_Future_M204_Candidate_Data.classes_seeds ())
      val masks = Comma_MDD_Sparse_Parent_Issuer.make ctxt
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
              @{thms comma_mdd_sparse_mask_lookup.simps comma_phase_class_member
                comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def comma_crt_mdd_eval_raw.simps})
          val exact = Goal.prove ctxt [] [] (target index rows)
            (fn _ => auto_tac context)
        in (rows,exact) end
      fun branch index axis children =
        let
          val unique = distinct (op =) children
          val child_results = map (fn child => (child,issue child)) unique
          val child_rows = map (fn (child,(rows,_)) => (child,dest_rows rows)) child_results
          val labels = sort_distinct int_ord (maps (map fst o snd) child_rows)
          val period = nth [3,4,7,11] axis
          val literal_eq = #issue masks {period=period,children=children,labels=labels,child_rows=child_rows}
          val rows = Thm.term_of (Thm.rhs_of literal_eq)
          val child_table = HOLogic.mk_list childT (map (fn (child,(rows,_)) =>
            HOLogic.mk_prod (nat child,rows)) child_results)
          val context = base |> Simplifier.add_simps
            ([equation index] @ map (#2 o #2) child_results @
              @{thms comma_mdd_child_rows_lookup.simps comma_mdd_sparse_mask_lookup.simps})
          val rewrite = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp (Thm.symmetric literal_eq)
          val goal = target index rows
          val exact = Goal.prove ctxt [] [] goal (fn _ =>
            simp_tac rewrite 1 THEN
            resolve_tac context [@{thm allI}] 1 THEN
            resolve_tac context [@{thm allI}] 1 THEN
            resolve_tac context [@{thm comma_mdd_sparse_parent_exact}] 1 THEN
            auto_tac context)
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
end
