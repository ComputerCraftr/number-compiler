theory Comma_M204_MDD_Mask_Literal
  imports Comma_Symbolic_Future_MDD_Mask_Product.Comma_M204_MDD_Mask_Product
begin

unbundle bit_operations_syntax

text \<open>Sorted sparse label-to-mask lookup. Its early exit is valid for
sorted rows, and an absent label has zero support. The literal rows below are
issued from the already authenticated branch, with kernel equalities for
every residue and packed union.\<close>

fun comma_mdd_sparse_mask_lookup :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_mdd_sparse_mask_lookup [] cid = 0"
| "comma_mdd_sparse_mask_lookup ((label,bits)#rows) cid =
    (if cid < label then 0 else if cid = label then bits else comma_mdd_sparse_mask_lookup rows cid)"

lemma comma_mdd_sparse_mask_lookup_absent:
  assumes "cid \<notin> fst ` set rows"
  shows "comma_mdd_sparse_mask_lookup rows cid = 0"
  using assms by (induction rows) (auto split: prod.splits if_splits)

lemma comma_mdd_phase_mask_residue:
  "comma_phase_mask (\<lambda>p. p mod period = j) = comma_phase_class period 0 j"
  by (simp add: comma_phase_class_def)

lemma comma_mdd_phase_mask_and_full:
  "comma_phase_mask P AND mask 924 = comma_phase_mask P"
  by (rule bit_eqI) (auto simp: comma_phase_mask_bit bit_simps)

lemma comma_mdd_phase_class_and_full:
  "comma_phase_class period shift j AND mask 924 = comma_phase_class period shift j"
  by (simp add: comma_phase_class_def comma_mdd_phase_mask_and_full)

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Future_MDD_Mask_Literal"
    "future" NONE NONE "literal-branch-4716-masks" (fn _ =>
  let
    val ctxt = Local_Theory.target_of lthy
    val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
    val nat = HOLogic.mk_number @{typ nat}
    val or_head = Term.head_of @{term "a OR b :: nat"}
    fun literal value = (case try HOLogic.dest_number value of
      SOME (typ,n) => typ = @{typ nat} andalso n >= 0 | NONE => false)
    val or_pattern = Term.map_aterms
      (fn Free (name,typ) => Var ((name,0),typ) | atom => atom) @{term "a OR b :: nat"}
    val packed_or = Simplifier.make_simproc ctxt
      {name="comma_mdd_literal_mask_or",kind=Simplifier.Simproc,lhss=[or_pattern],
       proc=fn _ => fn _ => fn ct =>
         (case strip_comb (Thm.term_of ct) of
           (head,[left,right]) =>
             if head = or_head andalso literal left andalso literal right
             then SOME (#theorem (#mask_or masks left right)) else NONE
         | _ => NONE), identifier=[]}
    val input_labels = [0,5,1,78,11,1,1,1,304,1,1]
    val labels = [0,1,5,11,78,304]
    val guards = map (fn i => #guard masks 11 0 i) (0 upto 10)
    val unary_one_guard = Simplifier.full_simplify
      (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm One_nat_def}) (nth guards 1)
    val _ = if Thm.term_of (Thm.lhs_of unary_one_guard) aconv
        @{term "comma_phase_class 11 0 (Suc 0)"} then ()
      else error "Unary-one guard conversion changed its request"
    fun guard_value i = Thm.term_of (Thm.rhs_of (nth guards i))
    fun combine [] = error "mask label has no residues"
      | combine [last] = (guard_value last, [])
      | combine (first::rest) =
          let
            val (tail, facts) = combine rest
            val eq = #theorem (#mask_or masks (guard_value first) tail)
          in (Thm.term_of (Thm.rhs_of eq), eq::facts) end
    fun one label =
      let
        val positions = map fst (filter (fn (_,value) => value = label) (map_index I input_labels))
        val (literal, unions) = combine positions
        val requested = @{term comma_m204_branch_4716_class_mask} $ nat label
        val symbolic_context = ctxt |> Simplifier.add_simps
          @{thms comma_m204_branch_4716_class_mask_def comma_mdd_branch_class_mask_def
            comma_indexed_phase_union_def comma_mdd_leaf_class_mask_def comma_mask_union.simps
            comma_mdd_phase_mask_and_full comma_mdd_phase_class_and_full comma_mdd_phase_mask_residue
            comma_mask_and_zero comma_mask_or_zero upt_rec}
        val first_eq = Simplifier.rewrite symbolic_context (Thm.cterm_of ctxt requested)
        val numeral_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
          @{thms One_nat_def[symmetric] Suc_1 Suc_numeral add_num_simps}
        val normalized = Simplifier.rewrite numeral_context (Thm.rhs_of first_eq)
        val literal_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_proc packed_or |>
          Simplifier.add_simps (unary_one_guard :: guards @ unions)
        val second_eq = Simplifier.rewrite literal_context (Thm.rhs_of normalized)
        val _ = if Thm.term_of (Thm.rhs_of second_eq) aconv literal then ()
          else error ("branch mask did not reduce to its packed receipt for class " ^ Int.toString label ^
            "; reduced=" ^ Syntax.string_of_term ctxt (Thm.term_of (Thm.rhs_of second_eq)) ^
            "; expected=" ^ Syntax.string_of_term ctxt literal)
        val exact = Thm.transitive first_eq (Thm.transitive normalized second_eq) RS @{thm meta_eq_to_obj_eq}
        val _ = if null (Thm.hyps_of exact) andalso Thm.nprems_of exact = 0 andalso
            null (Thm.tpairs_of exact) then () else error "literal support receipt is conditional"
      in (label,literal,exact) end
    val entries = map one labels
    val pairT = HOLogic.mk_prodT (@{typ nat}, @{typ nat})
    val values = HOLogic.mk_list pairT
      (map (fn (label,bits,_) => HOLogic.mk_prod (nat label,bits)) entries)
    val ((_,(_,definition)), lthy1) = Local_Theory.define
      ((Binding.name "comma_m204_branch_4716_literal_masks", NoSyn),
       ((Binding.name "comma_m204_branch_4716_literal_masks_def", []), values)) lthy
    val (_, lthy2) = Local_Theory.note
      ((Binding.name "comma_m204_branch_4716_literal_receipts", []), map #3 entries) lthy1
    val (_, lthy3) = Local_Theory.note
      ((Binding.name "comma_m204_branch_4716_literal_definition", []), [definition]) lthy2
  in lthy3 end)
\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val unary = Simplifier.full_simplify
      (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm One_nat_def})
      @{thm comma_m204_branch_4716_literal_receipts(2)}
    val (left,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of unary))
    val _ = if left aconv @{term "comma_m204_branch_4716_class_mask (Suc 0)"} then ()
      else error "Unary-one class mask conversion changed its exact left-hand side"
    val (_,lthy') = Local_Theory.note
      ((Binding.name "comma_m204_branch_4716_literal_unary_one",[]),[unary]) lthy
  in lthy' end
\<close>

theorem comma_m204_branch_4716_literal_lookup:
  "comma_mdd_sparse_mask_lookup comma_m204_branch_4716_literal_masks cid =
    comma_m204_branch_4716_class_mask cid"
proof (cases "cid \<in> set [0,1,5,11,78,304]")
  case True
  note unary_one = comma_m204_branch_4716_literal_unary_one
  then show ?thesis using True
    by (auto simp: comma_m204_branch_4716_literal_masks_def
      comma_m204_branch_4716_literal_receipts unary_one)
next
  case False
  have absent: "cid \<notin> set [0,5,1,78,11,1,1,1,304,1,1]" using False by simp
  show ?thesis using comma_m204_branch_4716_absent_class_zero[OF absent] False
    by (auto simp: comma_m204_branch_4716_literal_masks_def)
qed

corollary comma_m204_branch_4716_literal_lookup_exact:
  "comma_phase_member (comma_mdd_sparse_mask_lookup comma_m204_branch_4716_literal_masks cid) p \<longleftrightarrow>
    (p < 924 \<and> comma_crt_mdd_eval_phase [3,4,7,11] comma_m204_candidate_nodes p 4716 = Some cid)"
  by (simp only: comma_m204_branch_4716_literal_lookup comma_m204_branch_4716_class_mask_exact)

lemma comma_m204_branch_4716_literal_sorted:
  "sorted_wrt (<) (map fst comma_m204_branch_4716_literal_masks)"
  by (simp add: comma_m204_branch_4716_literal_masks_def)

ML \<open>
  val checked = @{thms comma_mdd_sparse_mask_lookup_absent comma_m204_branch_4716_literal_receipts
    comma_m204_branch_4716_literal_lookup comma_m204_branch_4716_literal_lookup_exact
    comma_m204_branch_4716_literal_sorted};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Literal sparse M204 branch masks" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Literal branch mask lookup"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
