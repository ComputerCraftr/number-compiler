theory Comma_Symbolic_B32_Row_Square
  imports Comma_Symbolic_B32_Row_Profile.Comma_Symbolic_B32_Row_Profile
begin

text \<open>The row issuer constructs precisely one checked join for every
literal predecessor row, in its original class order. The theorem assembly
uses those receipts directly; the whole-square converter is only a fixture
comparison and is not a premise of the new issuer.\<close>

ML \<open>
structure Comma_Sparse_Row_Square =
struct
  fun make ctxt session allow_stops =
    let
      val engine = if allow_stops then Comma_Sparse_Levels.make_full ctxt session
        else Comma_Sparse_Levels.make ctxt session
      val eq_cons = @{lemma "R x y \<Longrightarrow> list_all2 R xs ys \<Longrightarrow>
        list_all2 R (x#xs) (y#ys)" by simp}
      val eq_nil = @{lemma "list_all2 R [] []" by simp}
      fun issue span predecessor =
        Comma_Proof_Profile.semantic_scope session "sparse-dyadic" NONE NONE
          "dyadic-level" (fn parent => let
            val rows = HOLogic.dest_list predecessor
            val _ = if length rows = 46 then () else error "row square requires 46 classes"
            val _ = Comma_Sparse_Row_Profile.report span predecessor
            fun row (cid,input) =
              Comma_Proof_Profile.detail_scope session "sparse-dyadic" (SOME cid) parent
                "receiver-row" (fn _ =>
                  let
                    val receipt = #compact_join engine span input predecessor
                    val expected = @{term comma_sparse_compact} $
                      (@{term comma_guarded_decade_join} $ HOLogic.mk_number @{typ nat} span $ input $
                        (@{term comma_sparse_receive} $ predecessor))
                    val _ = if Thm.term_of (Thm.lhs_of receipt) aconv expected andalso
                      null (Thm.hyps_of receipt) andalso Thm.nprems_of receipt = 0 andalso
                      null (Thm.tpairs_of receipt) then () else error "foreign row join receipt"
                  in receipt RS @{thm meta_eq_to_obj_eq} end)
            val receipts = map_index row rows
            val _ = if length receipts = 46 then () else error "missing row join receipt"
            val relation = @{term "\<lambda>left result. comma_sparse_compact
                (comma_guarded_decade_join n left (comma_sparse_receive rows)) = result"}
              |> Term.subst_free [(@{term "n::nat"},HOLogic.mk_number @{typ nat} span),
                  (@{term "rows::comma_guarded_row list"},predecessor)]
            val row_cons = Drule.infer_instantiate ctxt
              [(("R",0),Thm.cterm_of ctxt relation)] eq_cons
            val row_nil = Drule.infer_instantiate ctxt
              [(("R",0),Thm.cterm_of ctxt relation)] eq_nil
            val chain = fold_rev (fn fact => fn tail => row_cons OF [fact,tail]) receipts row_nil
            val square = @{thm comma_sparse_square_from_row_receipts} OF [chain]
            val (lhs,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of square))
            val expected = @{term comma_sparse_square} $ HOLogic.mk_number @{typ nat} span $ predecessor
            val output = HOLogic.dest_list rhs
            val _ = if lhs aconv expected andalso length output = 46 andalso
              null (Thm.hyps_of square) andalso Thm.nprems_of square = 0 andalso
              null (Thm.tpairs_of square) then () else error "square assembly changed class order"
          in square end)
      fun advance seeds level previous =
        let
          val _ = if level >= 0 andalso level < 5 then () else error "invalid source dyadic level"
          val nat = HOLogic.mk_number @{typ nat}
          val levels = @{term comma_sparse_levels}
          val prior_request = levels $ nat level $ seeds
          val _ = if Thm.term_of (Thm.lhs_of previous) aconv prior_request andalso
            null (Thm.hyps_of previous) andalso Thm.nprems_of previous = 0 andalso
            null (Thm.tpairs_of previous) then () else error "foreign predecessor level theorem"
          val predecessor = Thm.term_of (Thm.rhs_of previous)
          val step = Drule.infer_instantiate ctxt
            [(("k",0),Thm.cterm_of ctxt (nat level)),(("rows",0),Thm.cterm_of ctxt seeds)]
            @{thm comma_sparse_levels.simps(2)} |> mk_meta_eq
          val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
          val normalized_index = Conv.fun_conv (Conv.arg_conv (Simplifier.rewrite arithmetic))
            (Thm.lhs_of step)
          val prefix = Thm.transitive (Thm.symmetric normalized_index) step
          val power_request = @{term "(2::nat) ^ k"} |> (fn t =>
            Term.subst_free [(@{term "k::nat"},nat level)] t)
          val power_rules = arithmetic |> Simplifier.add_simps
            @{thms power_numeral_even power_numeral_odd power_one_right power_0}
          val power_eq = Simplifier.rewrite power_rules (Thm.cterm_of ctxt power_request)
          val span_term = Thm.term_of (Thm.rhs_of power_eq)
          val (typ,span_number) = HOLogic.dest_number span_term
          val _ = if typ = @{typ nat} andalso span_number = IntInf.pow (2,level) then ()
            else error "source dyadic span did not reduce"
          val lifted = Thm.combination
            (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt @{term comma_sparse_square})) power_eq)
            previous
          val row_square = issue (IntInf.toInt span_number) predecessor RS @{thm eq_reflection}
          val result = Thm.transitive prefix (Thm.transitive lifted row_square)
          val expected = levels $ nat (level+1) $ seeds
          val _ = if Thm.term_of (Thm.lhs_of result) aconv expected andalso
            length (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result))) = 46 andalso
            null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
            null (Thm.tpairs_of result) then () else error "source dyadic successor changed request"
        in result end
    in {issue=issue,advance=advance} end
end
\<close>

ML \<open>
  val ctxt = @{context};
  val empty = @{term "[]::comma_guarded_row"};
  val first = @{term "[(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2)),(2,Comma_Guarded_Live 1)]::comma_guarded_row"};
  val second = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val seeds = HOLogic.mk_list @{typ comma_guarded_row} (first :: second :: replicate 44 empty);
  val legacy = Comma_Sparse_Levels.make_full ctxt "Comma_Symbolic_B32_Row_Square";
  val base = #base legacy seeds;
  val predecessor = Thm.term_of (Thm.rhs_of base);
  val builder = Comma_Sparse_Row_Square.make ctxt "Comma_Symbolic_B32_Row_Square" true;
  val receipt = #issue builder 1 predecessor;
  val advanced = #advance builder seeds 0 base;
  val reference = #square legacy seeds 0 base;
  val (_,result) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of receipt));
  val _ = if result aconv Thm.term_of (Thm.rhs_of reference) andalso
      Thm.term_of (Thm.lhs_of advanced) aconv Thm.term_of (Thm.lhs_of reference) andalso
      Thm.term_of (Thm.rhs_of advanced) aconv Thm.term_of (Thm.rhs_of reference) then ()
    else error "row assembled B2 differs from existing exact square";
  val _ = if null (Thm_Deps.all_oracles [receipt,advanced,reference]) andalso
      not (Thm_Deps.has_skip_proof [receipt,advanced,reference]) then ()
    else error "row square fixture uses oracle or skipped proof";
  val checked = @{thms comma_sparse_square_from_row_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact dyadic row square"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
