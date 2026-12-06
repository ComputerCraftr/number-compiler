theory Comma_Branch_Period_Instance
  imports Comma_Return_Instance.Comma_Return_Instance
begin

text \<open>The ordered source-cycle row is the selected branch.  When its
next row is Z, the checked marker sibling theorem rules out unboundedness of
the corresponding N child for every admitted physical exponent in that
phase.  The bridge below states the legacy consumer's actual safety
semantics (no infinite literal continuation), without rebuilding a separate
314-choice occurrence tree or requiring a structural termination proof for
each losing child.\<close>

theorem comma_nine_selected_z_sibling_no_infinite_path:
  assumes index: "i < length comma_source_live_cycle_candidate"
    and selected: "fst (comma_source_live_cycle_candidate !
      (Suc i mod length comma_source_live_cycle_candidate)) = (Comma_Z,a,r)"
    and exponent: "5 \<le> p"
    and phase: "p mod 924 = r"
  shows "\<not> (\<exists>path :: nat \<Rightarrow> nat.
    path 0=comma_boundary_value (Comma_N,a,r) p \<and>
    (\<forall>j. comma_child (path j) (path (Suc j))))"
proof
  assume infinite:
    "\<exists>path :: nat \<Rightarrow> nat.
      path 0=comma_boundary_value (Comma_N,a,r) p \<and>
      (\<forall>j. comma_child (path j) (path (Suc j)))"
  then obtain path where initial:
      "path 0=comma_boundary_value (Comma_N,a,r) p"
    and edges: "\<And>j. comma_child (path j) (path (Suc j))"
    by blast
  have unbounded: "comma_literal_unbounded (comma_boundary_value (Comma_N,a,r) p)"
    by (rule comma_literal_infinite_path_unbounded[OF initial edges])
  have rejected: "\<not> comma_literal_unbounded
      (comma_boundary_value (Comma_N,a,r) p)"
    by (rule comma_checked_cycle_selected_z_rejects_n
      [OF index selected exponent phase])
  show False using unbounded rejected by contradiction
qed

theorem comma_nine_all_selected_z_siblings_no_infinite_path:
  "\<forall>i < length comma_source_live_cycle_candidate. \<forall>a r p.
    fst (comma_source_live_cycle_candidate !
      (Suc i mod length comma_source_live_cycle_candidate)) = (Comma_Z,a,r) \<longrightarrow>
    5 \<le> p \longrightarrow> p mod 924 = r \longrightarrow>
    (\<not> (\<exists>path :: nat \<Rightarrow> nat.
      path 0=comma_boundary_value (Comma_N,a,r) p \<and>
      (\<forall>j. comma_child (path j) (path (Suc j)))))"
  by (intro allI impI; blast intro: comma_nine_selected_z_sibling_no_infinite_path)

theorem comma_nine_return_has_infinite_continuation:
  "\<exists>path :: nat \<Rightarrow> nat. path 0=19999999999 \<and>
    (\<forall>j. comma_child (path j) (path (Suc j)))"
  by (rule comma_nine_ray_infinite)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_nine_selected_z_sibling_no_infinite_path
      comma_nine_all_selected_z_siblings_no_infinite_path
      comma_nine_return_has_infinite_continuation})
    then () else error "Concrete comma safe source cycle depends on an oracle";
\<close>
end
