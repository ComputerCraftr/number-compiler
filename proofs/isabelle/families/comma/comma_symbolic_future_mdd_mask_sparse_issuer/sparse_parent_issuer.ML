(* Exact literal conversion only. Callers must independently authenticate
   branch, coverage, and child semantics through comma_mdd_sparse_parent_exact. *)
structure Comma_MDD_Sparse_Parent_Issuer =
struct
  fun make_with ctxt extra =
    let
      val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val natT = @{typ nat}
      val nat = HOLogic.mk_number natT
      val rowT = HOLogic.mk_prodT (natT,natT)
      val rowsT = HOLogic.listT rowT
      val childT = HOLogic.mk_prodT (natT,rowsT)
      val and_head = Term.head_of @{term "a AND b :: nat"}
      val or_head = Term.head_of @{term "a OR b :: nat"}
      val phase_head = @{term comma_phase_class}
      fun natural t =
        (case try HOLogic.dest_number t of
          SOME (typ,n) => if typ = natT andalso n >= 0 then SOME n else NONE
        | NONE => NONE)
      fun pattern t = Term.map_aterms
        (fn Free (name, typ) => Var ((name,0),typ) | atom => atom) t
      val packed = Simplifier.make_simproc ctxt
        {name="comma_mdd_sparse_parent_packed",kind=Simplifier.Simproc,
         lhss=map pattern [@{term "a AND b :: nat"}, @{term "a OR b :: nat"},
           @{term "comma_phase_class a b c"}],
         proc=fn _ => fn _ => fn ct =>
           (case strip_comb (Thm.term_of ct) of
             (head,[a,b]) =>
               (case (natural a,natural b) of
                 (SOME _,SOME _) =>
                   if head = and_head then SOME (#theorem (#mask_and guards a b))
                   else if head = or_head then SOME (#theorem (#mask_or guards a b))
                   else NONE
               | _ => NONE)
           | (head,[period,shift,slot]) =>
               (case (natural period,natural shift,natural slot) of
                 (SOME period_value,SOME 0,SOME slot_value) =>
                   if head = phase_head andalso member (op =) [3,4,7,11] period_value andalso
                       slot_value < period_value
                   then SOME (#guard guards period_value 0 slot_value) else NONE
               | _ => NONE)
           | _ => NONE), identifier=[]}
      fun sorted xs = (case xs of [] => true | [_] => true
        | a::b::rest => a < b andalso sorted (b::rest))
      fun number t = (case natural t of SOME n => n | NONE => error "Nonliteral sparse mask")
      fun issue {period,children,labels,child_rows} =
        let
          val _ = if member (op =) [3,4,7,11] period andalso length children = period
            andalso sorted labels andalso forall (fn n => n >= 0 andalso n < 4716) labels
            then () else error "Invalid sparse parent request"
          val child_keys = map fst child_rows
          val _ = if distinct (op =) child_keys = child_keys andalso forall (fn child => member (op =) child_keys child) children
            andalso forall (fn (_,rows) => sorted (map fst rows) andalso
              forall (fn (cid,bits) => cid >= 0 andalso cid < 4716 andalso
                member (op =) labels cid andalso can number bits) rows) child_rows
            then () else error "Sparse child rows are malformed or uncovered"
          val child_table = HOLogic.mk_list childT
            (map (fn (id,rows) => HOLogic.mk_prod (nat id,
              HOLogic.mk_list rowT (map (fn (cid,bits) => HOLogic.mk_prod (nat cid,bits)) rows))) child_rows)
          val requested = @{term comma_mdd_sparse_parent} $ nat period $
            HOLogic.mk_list natT (map nat children) $ HOLogic.mk_list natT (map nat labels) $
            (@{term comma_mdd_child_rows_lookup} $ child_table)
          val context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_proc packed |>
            Simplifier.add_simps @{thms comma_mdd_sparse_parent_def comma_mdd_branch_class_mask_def
              comma_indexed_phase_union_def comma_mdd_child_rows_lookup.simps comma_mdd_sparse_mask_lookup.simps
              comma_mask_union.simps comma_mdd_phase_mask_residue upt_rec
              list.map list.size list.case zip.simps prod.case} |>
            Simplifier.add_simps extra
          val first = Simplifier.rewrite context (Thm.cterm_of ctxt requested)
          val numerals = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
            @{thms One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps}
          val normalized = Simplifier.rewrite numerals (Thm.rhs_of first)
          val unary_one = Simplifier.full_simplify
            (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm One_nat_def})
            (#guard guards period 0 1)
          val literal_context = put_simpset HOL_basic_ss ctxt |>
            Simplifier.add_proc packed |> Simplifier.add_simp unary_one |>
            Simplifier.add_simps @{thms list.case list.map list.size zip.simps prod.case
              comma_mask_union.simps comma_mdd_child_rows_lookup.simps
              comma_mdd_sparse_mask_lookup.simps}
          val literal = Simplifier.rewrite literal_context (Thm.rhs_of normalized)
          val theorem = Thm.transitive first (Thm.transitive normalized literal)
          val raw = (case try HOLogic.dest_list (Thm.term_of (Thm.rhs_of theorem)) of
              SOME rows => rows
            | NONE => error ("Sparse parent conversion left a nonliteral row list (period " ^
                string_of_int period ^ ", " ^ string_of_int (length labels) ^ " labels)"))
          fun shape depth t =
            if depth = 0 then "..." else
            (case strip_comb t of
              (Const (name,_), args) => Long_Name.base_name name ^
                (if null args then "" else "(" ^
                  commas (map (shape (depth - 1)) (take (Int.min (3, length args)) args)) ^ ")")
            | _ => "nonconstant")
          val checked = map (fn t => let val (id,bits) = HOLogic.dest_prod t
            val cid = number id
            val value = (case natural bits of SOME n => n | NONE =>
              error ("Nonliteral sparse mask for class " ^ string_of_int cid ^
                "; shape " ^ shape 3 bits))
            in (cid, value) end) raw
          val _ = if map fst checked = labels andalso
              null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso null (Thm.tpairs_of theorem)
            then () else error "Sparse parent conversion did not return exact literal rows"
          val _ = if Thm.term_of (Thm.lhs_of theorem) aconv requested then ()
            else error "Sparse parent conversion changed its input"
        in theorem end
    in {issue=issue} end
  fun make ctxt = make_with ctxt []
end
