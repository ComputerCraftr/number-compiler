theory Comma_Return_Instance
  imports Comma_Source_Cycle_Sibling.Comma_Source_Cycle_Sibling
begin

text \<open>The concrete return authority is the checked ordered physical
source cycle.  Its 314 ordered rows transport the exact source and exponent
phase; repetition advances the exponent by 924 and each cycle contributes at
least 314 literal steps.  This instance does not reconstruct the same return
from a separate occurrence-by-occurrence macro-choice checker.\<close>

theorem comma_nine_ray_returns:
  "\<exists>weight\<ge>k*314. comma_literal_path weight
    (comma_boundary_value (Comma_N,2,10) 10)
    (comma_boundary_value (Comma_N,2,10) (10+k*924))"
  by (rule comma_source_cycle_ray_returns_bounded)

theorem comma_nine_ray_infinite:
  "\<exists>path :: nat \<Rightarrow> nat. path 0=19999999999 \<and>
    (\<forall>j. comma_child (path j) (path (Suc j)))"
proof -
  have live: "comma_literal_unbounded
      (comma_boundary_value (Comma_N,2,10) 10)"
    unfolding comma_literal_unbounded_def
  proof (intro allI)
    fix bound
    obtain weight where lower: "bound*314 \<le> weight"
      and path: "comma_literal_path weight
        (comma_boundary_value (Comma_N,2,10) 10)
        (comma_boundary_value (Comma_N,2,10) (10+bound*924))"
      using comma_nine_ray_returns by blast
    have "bound \<le> bound*314"
      by (simp add: mult_le_cancel_left1)
    then show "\<exists>weight\<ge>bound. \<exists>target.
        comma_literal_path weight
          (comma_boundary_value (Comma_N,2,10) 10) target"
      using lower path by (meson order_trans)
  qed
  show ?thesis
    using comma_literal_unbounded_infinite_path[OF live]
    by (simp add: comma_boundary_value_def comma_near_boundary_def)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_nine_ray_returns comma_nine_ray_infinite})
    then () else error "Concrete comma source-cycle return depends on an oracle";
\<close>
end
