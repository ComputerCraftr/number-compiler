theory Comma_Semantic_Rank_Bridge
  imports Comma_Semantic_Total_Macro.Comma_Semantic_Total_Macro
begin

corollary comma_semantic_boundary_macro_exists_from_rank:
  assumes checked: "comma_decade_rank_check rank"
    and valid: "comma_boundary_valid q"
  shows "comma_semantic_macro_defined q"
  by (rule comma_semantic_boundary_macro_exists[OF _ valid])
    (use comma_decade_checked_rank_totality[OF checked] in blast)

ML \<open>
  val checked = @{thms comma_semantic_boundary_macro_exists_from_rank};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Semantic rank bridge" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Semantic rank bridge"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
