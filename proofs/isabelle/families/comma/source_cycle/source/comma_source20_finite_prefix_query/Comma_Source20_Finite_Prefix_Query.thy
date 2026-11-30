theory Comma_Source20_Finite_Prefix_Query
  imports Comma_Source20_Query_Contract.Comma_Source20_Query_Contract
    Comma_Source20_Finite_Prefix_Program.Comma_Source20_Finite_Prefix_Program
begin

fun comma_source20_fold_program_cut :: "comma_source20_sector_program list \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_source20_fold_program_cut [] i = 100003"
| "comma_source20_fold_program_cut
    (Comma_Source20_Sector start duration target f p L period offsets # tail) i =
    (if i < duration then start + (i div L)*period + offsets!(i mod L)
     else if i = duration then target
     else comma_source20_fold_program_cut tail (i-duration))"

lemma comma_source20_fold_program_cut_path:
  assumes chain: "comma_source20_program_chain source programs"
    and checked: "list_all comma_source20_sector_program_checked programs"
    and bound: "i \<le> comma_source20_program_duration programs"
  shows "comma_literal_path i source (comma_source20_fold_program_cut programs i)"
  using chain checked bound
proof (induction programs arbitrary: source i)
  case Nil
  then show ?case by (simp add: comma_literal_path.zero)
next
  case (Cons program tail)
  obtain start duration target f p L period offsets where
    row: "program = Comma_Source20_Sector start duration target f p L period offsets"
    by (cases program) blast
  have initial: "source=start" and tail_chain: "comma_source20_program_chain target tail"
    and row_checked: "comma_source20_sector_program_checked program"
    and tail_checked: "list_all comma_source20_sector_program_checked tail"
    and all_bound: "i \<le> duration + comma_source20_program_duration tail"
    using Cons.prems by (simp_all add: row)
  have endpoint: "comma_literal_path duration source target"
    using row_checked initial by (simp add: row comma_unique_literal_path_literal)
  show ?case
  proof (cases i duration rule: linorder_cases)
    case less
    have "comma_literal_path i start (start + (i div L)*period + offsets!(i mod L))"
      by (rule comma_source20_program_cut_exact(1)[OF row_checked[unfolded row] less])
    then show ?thesis using less initial by (simp add: row)
  next
    case equal
    then show ?thesis using endpoint by (simp add: row)
  next
    case greater
    have "i-duration \<le> comma_source20_program_duration tail" using all_bound by arith
    then have "comma_literal_path (i-duration) target (comma_source20_fold_program_cut tail (i-duration))"
      by (rule Cons.IH[OF tail_chain tail_checked])
    from comma_literal_path_append[OF endpoint this] greater
    show ?thesis by (simp add: row)
  qed
qed

definition comma_source20_finite_prefix_cut :: "nat \<Rightarrow> nat" where
  "comma_source20_finite_prefix_cut i =
    (if i < 3 then [20,22,46] ! i
     else comma_source20_fold_program_cut comma_source20_finite_programs (i-3))"

lemma comma_source20_startup_paths:
  "comma_literal_path 0 20 20"
  "comma_literal_path 1 20 22"
  "comma_literal_path 2 20 46"
  "comma_literal_path 3 20 107"
proof -
  show zero: "comma_literal_path 0 20 20" by (rule comma_literal_path.zero)
  show one: "comma_literal_path 1 20 22"
    unfolding One_nat_def by (rule comma_literal_path_snoc[OF zero comma_source20_startup_edges(1)])
  have "comma_literal_path (Suc 1) 20 46"
    by (rule comma_literal_path_snoc[OF one comma_source20_startup_edges(2)])
  then show "comma_literal_path 2 20 46" by (simp only: numeral_2_eq_2 One_nat_def)
  show "comma_literal_path 3 20 107" by (rule comma_source20_startup)
qed

theorem comma_source20_finite_prefix_query_exact:
  assumes bound: "i \<le> 1939"
  shows "comma_source20_exact_query i = comma_source20_finite_prefix_cut i"
proof (rule comma_source20_query_prefix_path)
  show "i \<le> 412987858" using bound by arith
  show "comma_literal_path i 20 (comma_source20_finite_prefix_cut i)"
  proof (cases "i < 3")
    case True
    then have "i=0 \<or> i=1 \<or> i=2" by arith
    then show ?thesis using comma_source20_startup_paths
      by (auto simp: comma_source20_finite_prefix_cut_def)
  next
    case False
    have steps: "i-3 \<le> comma_source20_program_duration comma_source20_finite_programs"
      using bound comma_source20_program_chain_exact(2) by arith
    have "comma_literal_path (i-3) 107 (comma_source20_fold_program_cut comma_source20_finite_programs (i-3))"
      by (rule comma_source20_fold_program_cut_path[OF comma_source20_program_chain_exact(1)
        comma_source20_finite_programs_checked steps])
    from comma_literal_path_append[OF comma_source20_startup_paths(4) this] False
    show ?thesis by (simp add: comma_source20_finite_prefix_cut_def)
  qed
qed

ML \<open>
  val checked = @{thms comma_source20_fold_program_cut_path comma_source20_finite_prefix_query_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact source20 finite prefix query"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
