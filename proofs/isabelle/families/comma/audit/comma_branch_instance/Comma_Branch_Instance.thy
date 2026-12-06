theory Comma_Branch_Instance
  imports Comma_Semantic_Branch_Z2.Comma_Semantic_Branch_Z2
begin

text \<open>The source-issued semantic theorem proves the zero child has
no infinite literal continuation, independently of the legacy Return audit.\<close>


theorem comma_zero_child_has_no_infinite_literal_path:
  assumes "5\<le>p" "p mod 924=10"
  shows "\<not>(\<exists>path :: nat \<Rightarrow> nat. path 0=comma_boundary_value
    (Comma_Z,2,10) p \<and> (\<forall>j. comma_child (path j) (path (Suc j))))"
  by (rule comma_semantic_zero_child_no_infinite_literal_path[OF assms])

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_zero_child_has_no_infinite_literal_path})
    then () else error "Concrete first-sibling termination uses an oracle";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-issued zero-child literal termination"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    @{thms comma_zero_child_has_no_infinite_literal_path};
\<close>
end
