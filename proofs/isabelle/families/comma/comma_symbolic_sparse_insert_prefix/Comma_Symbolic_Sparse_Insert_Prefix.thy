theory Comma_Symbolic_Sparse_Insert_Prefix
  imports Comma_Symbolic_B32_Dyadic.Comma_Symbolic_B32_Dyadic
begin

text \<open>Insertion scans result labels until the first match. These exact
prefix rules keep the existing fold order and only join matching guards.\<close>

lemma comma_sparse_insert_absent_prefix:
  assumes "list_all (\<lambda>(_,result). result \<noteq> out) prefix"
  shows "comma_sparse_insert (bits,out) prefix = prefix @ [(bits,out)]"
  using assms by (induction prefix) (auto simp: list_all_Nil_iff list_all_Cons_iff split: prod.splits)

lemma comma_sparse_insert_first_match:
  assumes "list_all (\<lambda>(_,result). result \<noteq> out) prefix"
  shows "comma_sparse_insert (bits,out) (prefix @ (guard,out)#suffix) =
    prefix @ (bits OR guard,out)#suffix"
  using assms by (induction prefix) (auto simp: list_all_Nil_iff list_all_Cons_iff split: prod.splits)

lemma comma_sparse_insert_first_match_value:
  assumes clean: "list_all (\<lambda>(_,result). result \<noteq> out) prefix"
    and union: "bits OR guard = merged"
  shows "comma_sparse_insert (bits,out) (prefix @ (guard,out)#suffix) =
    prefix @ (merged,out)#suffix"
  using comma_sparse_insert_first_match[OF clean] union by simp

lemma comma_sparse_foldr_applied_nil:
  "foldr comma_sparse_insert [] acc = acc"
  by simp

lemma comma_sparse_foldr_applied_cons:
  "foldr comma_sparse_insert (x#xs) acc = comma_sparse_insert x (foldr comma_sparse_insert xs acc)"
  by simp

ML_file "sparse_insert_prefix.ML"

ML \<open>
  val ctxt = @{context};
  val issuer = Comma_Sparse_Insert_Prefix.make ctxt;
  val input = @{term "(1,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)::nat \<times> comma_guarded_decade"};
  val rows = @{term "[(2,Comma_Guarded_Live 1),(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine),(8,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val first = #insert issuer input rows;
  val expected = @{term "[(2,Comma_Guarded_Live 1),(5,Comma_Guarded_Stop 0 Comma_Terminal_Landmine),(8,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val _ = if Thm.term_of (Thm.rhs_of first) aconv expected then ()
    else error "prefix insert changed first-match semantics";
  val absent = #insert issuer @{term "(16,Comma_Guarded_Invalid)::nat \<times> comma_guarded_decade"} rows;
  val expected_absent = @{term "[(2,Comma_Guarded_Live 1),(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine),(8,Comma_Guarded_Stop 0 Comma_Terminal_Landmine),(16,Comma_Guarded_Invalid)]::comma_guarded_row"};
  val _ = if Thm.term_of (Thm.rhs_of absent) aconv expected_absent then ()
    else error "prefix insert changed absent-label semantics";
  val checked = @{thms comma_sparse_insert_absent_prefix comma_sparse_insert_first_match
    comma_sparse_foldr_applied_nil comma_sparse_foldr_applied_cons comma_sparse_insert_first_match_value};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse exact insert prefix"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles (first::absent::checked)) andalso
      not (Thm_Deps.has_skip_proof (first::absent::checked)) then ()
    else error "sparse insert fixture uses oracle or skipped proof";
\<close>
end
