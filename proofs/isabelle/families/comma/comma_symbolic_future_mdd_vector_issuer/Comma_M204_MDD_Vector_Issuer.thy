theory Comma_M204_MDD_Vector_Issuer
  imports Comma_Symbolic_Future_MDD_Lookup_Alignment.Comma_M204_MDD_Lookup_Alignment
    Comma_Symbolic_Future_MDD_Vector_Algebra.Comma_M204_MDD_Vector_Algebra
begin

unbundle bit_operations_syntax

lemma comma_mdd_vector_fold_nil:
  "foldr f [] z = z"
  by (simp add: comp_def)

lemma comma_mdd_vector_fold_cons:
  "foldr f (x#xs) z = f x (foldr f xs z)"
  by (simp add: comp_def)

lemma comma_mdd_vector_or_nil:
  "map2 (\<lambda>a b. (a::nat) OR b) [] [] = []"
  by simp

lemma comma_mdd_vector_or_cons:
  "map2 (\<lambda>a b. (a::nat) OR b) (a#xs) (b#ys) =
    (a OR b) # map2 (\<lambda>a b. a OR b) xs ys"
  by simp

ML_file "vector_parent.ML"

ML \<open>
  val ctxt = @{context};
  val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192};
  val full = Thm.term_of (Thm.rhs_of (#guard guards 1 0 0));
  val children = [0,5,1,78,11,1,1,1,304,1,1];
  val labels = [0,1,5,11,78,304];
  val rows = map (fn cid => (cid,[(cid,full)])) labels;
  val actual = Comma_MDD_Vector_Parent.issue ctxt
    {period=11,children=children,labels=labels,child_rows=rows};
  val expected = Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
    Simplifier.add_simp @{thm comma_m204_branch_4716_literal_masks_def})
    (Thm.cterm_of ctxt @{term comma_m204_branch_4716_literal_masks});
  val _ = if Thm.term_of (Thm.rhs_of actual) aconv Thm.term_of (Thm.rhs_of expected) andalso
      null (Thm.hyps_of actual) andalso Thm.nprems_of actual = 0 andalso
      null (Thm.tpairs_of actual) andalso null (Thm_Deps.all_oracles [actual]) andalso
      not (Thm_Deps.has_skip_proof [actual]) then ()
    else error "Vector parent did not match the clean 4716 receipt";
\<close>

end
