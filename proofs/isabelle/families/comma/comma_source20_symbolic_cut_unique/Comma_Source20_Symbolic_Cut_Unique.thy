theory Comma_Source20_Symbolic_Cut_Unique
  imports Comma_Source20_Symbolic_Weighted.Comma_Source20_Symbolic_Weighted
begin

text \<open>The physical writer's actual cuts are uniquely determined from 20
through the first fork. This is independent of graph or release admission.\<close>

theorem comma_source20_after_p5_cut_unique:
  assumes cut: "i \<le> 412985919"
  shows "comma_unique_literal_path (1939+i) 20 (comma_source20_after_p5_point i)"
proof -
  have bound: "1939+i \<le> 412987858" using cut by arith
  obtain target where unique: "comma_unique_literal_path (1939+i) 20 target"
    using comma_unique_literal_path_prefix[OF comma_source20_symbolic_prelude_unique bound]
    by blast
  have path: "comma_literal_path (1939+i) 20 (comma_source20_after_p5_point i)"
    by (rule comma_source20_after_p5_cut(1)[OF cut])
  have exact: "comma_source20_after_p5_point i = target"
    by (rule comma_unique_literal_path_endpoint[OF unique path])
  show ?thesis using unique exact by simp
qed

ML \<open>
  val checked = @{thms comma_source20_after_p5_cut_unique};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Source20 unique physical cuts" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source20 unique physical cuts"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
