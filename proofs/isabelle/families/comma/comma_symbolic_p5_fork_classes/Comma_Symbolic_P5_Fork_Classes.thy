theory Comma_Symbolic_P5_Fork_Classes
  imports Comma_Symbolic_Future_Class_Indexed_Wellformed.Comma_M204_Candidate_Indexed_Wellformed
begin

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_P5_Fork_Classes"
    "future" NONE NONE "p5-distinct-fork-class-paths" (fn _ =>
  let
    val ctxt = Local_Theory.target_of lthy
    val (table, size, lookup) =
      (case !Comma_M204_Table_Lookup.state of
        SOME data => data | NONE => error "M204 table lookup unavailable")
    val _ = if table aconv @{term comma_m204_candidate_nodes} andalso
        Thm.prop_of size aconv @{prop "length comma_m204_candidate_nodes = 6202"}
      then () else error "Unexpected M204 class table"
    val seeds = Vector.fromList (Comma_Future_M204_Candidate_Data.classes_seeds ())
    val roots = Comma_Future_M204_Candidate_Data.classes_roots
    val nat = HOLogic.mk_number @{typ nat}
    val nth_node = @{term "(!) :: nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat comma_crt_mdd_node"}
    fun equation index = Comma_Selected_List_Conversion.validate_equation
      (nth_node $ table $ nat index) (lookup index)
    fun path phase index =
      (case Vector.sub (seeds,index) of
        Comma_CRT_MDD_Arena.Seed_Leaf label => ([index], label)
      | Comma_CRT_MDD_Arena.Seed_Branch (axis,children) =>
          let val (rest,label) = path phase (nth children (phase mod nth [3,4,7,11] axis))
          in (index :: rest,label) end)
    val cases = [(2,5,1,1), (2,6,1,11), (2,7,1,19), (2,9,5,2462), (2,10,6,2463), (2,17,12,1), (3,5,1,9), (3,7,19,1), (3,18,374,1), (4,5,1,1292), (4,6,1,1), (4,8,776,1), (4,10,777,1), (5,5,1,1), (5,6,1,1), (5,8,1,31), (5,9,1,19), (6,5,1,1), (6,7,2,3641), (6,8,1382,3642), (7,5,5,1), (7,6,1652,31), (7,11,1,1), (8,5,1,1), (8,6,1886,1), (8,10,1887,4136), (9,5,667,4410), (9,6,1,1272), (9,7,1,1)]
    val class = @{term comma_symbolic_future_class}
    val some = @{term "Some :: nat \<Rightarrow> nat option"}
    fun prove (digit,phase,north,zero) is_zero =
      let
        val index = (if is_zero then 8 else 0) + digit - 2
        val (indices, actual) = path phase (nth roots index)
        val expected = if is_zero then zero else north
        val _ = if actual = expected then () else error "diagnostic class differs from proposal path"
        val kind = if is_zero then @{term Comma_Z} else @{term Comma_N}
        val state = HOLogic.mk_prod (kind, HOLogic.mk_prod (nat digit,nat phase))
        val prop = HOLogic.mk_Trueprop (HOLogic.mk_eq
          (class $ table $ @{term comma_m204_candidate_roots} $ state, some $ nat expected))
        val raw = @{term "comma_crt_mdd_eval_raw [3,4,7,11] comma_m204_candidate_nodes"}
          $ Abs ("axis", @{typ nat}, nat phase)
        fun step index rule rhs =
          let
            val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (raw $ nat index, rhs))
            val selected = equation index
            val exact_node = selected RS @{thm meta_eq_to_obj_eq}
            val numeral_forms = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm One_nat_def}
            val normalized = Simplifier.full_simplify numeral_forms selected
            val context = ctxt |> Simplifier.add_simps [size, selected, normalized]
            val solve = resolve_tac context [exact_node] ORELSE' simp_tac context
          in Goal.prove ctxt [] [] goal (fn _ =>
            (resolve_tac context [rule] THEN_ALL_NEW solve) 1) end
        fun prove_raw [] = error "Missing M204 class path"
          | prove_raw [leaf] =
              step leaf @{thm comma_crt_mdd_eval_raw_leaf} (some $ nat expected)
          | prove_raw (parent :: (rest as child :: _)) =
              (case Vector.sub (seeds,parent) of
                Comma_CRT_MDD_Arena.Seed_Branch (axis,children) =>
                  let
                    val rule = Drule.infer_instantiate ctxt
                      [(("axis",0), Thm.cterm_of ctxt (nat axis)),
                       (("children",0), Thm.cterm_of ctxt (HOLogic.mk_list @{typ nat} (map nat children)))]
                      @{thm comma_crt_mdd_eval_raw_branch}
                    val edge = step parent rule (raw $ nat child)
                  in @{thm trans} OF [edge, prove_raw rest] end
              | _ => error "M204 class path traverses a leaf")
        val selected = prove_raw indices
        val context = ctxt |> Simplifier.add_simps
          (selected :: @{thms comma_m204_candidate_table_indexed_wellformed
             comma_symbolic_future_class_def comma_m204_candidate_roots_def
             comma_crt_mdd_eval_phase_def comma_crt_mdd_eval_def})
      in Goal.prove ctxt [] [] prop (fn _ => simp_tac context 1) end
    val receipts = maps (fn item => [prove item false,prove item true]) cases
    val (_, lthy') = Local_Theory.note ((Binding.name "comma_p5_fork_class_paths", []), receipts) lthy
  in lthy' end)
\<close>

ML \<open>
  val checked = @{thms comma_p5_fork_class_paths};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 selected Fork class paths" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 selected Fork class paths"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
