theory Comma_Unique_Path_No_Interior_Fork
  imports Comma_Literal_Unique.Comma_Literal_Unique
    Comma_Decimal_Root_Pure.Comma_Decimal_Root_Pure
begin

ML_file "../../../shared/arithmetic/comma_entry_arithmetic/Proof_Dependency_Audit.ML"

text \<open>Two literal edges into the same value have the same predecessor.
An interior point of a unique path cannot offer two different following values.
These statements do not identify phase-labelled boundary representatives.\<close>

lemma comma_literal_edge_unique_predecessor:
  assumes "comma_child left target" "comma_child right target"
  shows "left = right"
  using comma_child_parent[OF assms(1)] comma_child_parent[OF assms(2)] by simp

lemma comma_literal_path_parent_iterate:
  assumes "comma_literal_path n source target"
  shows "(comma_parent ^^ n) target = source"
  using assms
proof (induction rule: comma_literal_path.induct)
  case (zero source)
  then show ?case by simp
next
  case (step source successor n target)
  have parent: "comma_parent successor = source"
    by (rule comma_child_parent[OF step.hyps(1)])
  show ?case using step.IH parent by (simp only: funpow.simps comp_apply)
qed

lemma comma_literal_path_split_at:
  assumes path: "comma_literal_path path_length source target" and bound: "index \<le> path_length"
  shows "\<exists>middle. comma_literal_path index source middle \<and>
    comma_literal_path (path_length-index) middle target"
  using path bound
proof (induction index arbitrary: path_length source)
  case 0
  then show ?case by (auto intro: comma_literal_path.zero)
next
  case (Suc index)
  obtain rest where path_length: "path_length = Suc rest" using Suc.prems(2) by (cases path_length) auto
  obtain following where edge: "comma_child source following" and tail: "comma_literal_path rest following target"
    using Suc.prems(1) path_length by (cases rule: comma_literal_path.cases) auto
  have smaller: "index \<le> rest" using Suc.prems(2) path_length by simp
  obtain middle where prefix: "comma_literal_path index following middle"
    and suffix: "comma_literal_path (rest-index) middle target"
    using Suc.IH[OF tail smaller] by blast
  have "comma_literal_path (Suc index) source middle"
    by (rule comma_literal_path.step[OF edge prefix])
  then show ?case using suffix path_length by auto
qed

lemma comma_literal_paths_common_target_share_suffix:
  assumes first: "comma_literal_path n first target"
    and second: "comma_literal_path m second target" and bound: "n \<le> m"
  shows "comma_literal_path (m-n) second first"
proof -
  have prefix_bound: "m-n \<le> m" by simp
  obtain middle where prefix: "comma_literal_path (m-n) second middle"
    and suffix: "comma_literal_path (m-(m-n)) middle target"
    using comma_literal_path_split_at[OF second prefix_bound] by blast
  have suffix': "comma_literal_path n middle target" using suffix bound by simp
  have same: "middle = first"
    using comma_literal_path_parent_iterate[OF first] comma_literal_path_parent_iterate[OF suffix'] by simp
  show ?thesis using prefix same by simp
qed

lemma comma_unique_path_interior_no_fork:
  assumes unique: "comma_unique_literal_path path_length source endpoint"
    and prefix: "comma_literal_path index source middle"
    and interior: "index < path_length"
  shows "\<forall>left right. comma_child middle left \<longrightarrow> comma_child middle right \<longrightarrow> left = right"
  using unique prefix interior
proof (induction arbitrary: index middle rule: comma_unique_literal_path.induct)
  case (zero source)
  then show ?case by simp
next
  case (step source successor n target)
  show ?case
  proof (cases index)
    case 0
    have middle: "middle = source" using step.prems(1) 0
      by (cases rule: comma_literal_path.cases) auto
    show ?thesis using step.hyps(1) by (simp add: middle)
  next
    case (Suc j)
    obtain first where edge: "comma_child source first" and tail: "comma_literal_path j first middle"
      using step.prems(1) Suc by (cases rule: comma_literal_path.cases) auto
    have "first = successor" using step.hyps(1)[of first] edge by simp
    then have tail': "comma_literal_path j successor middle" using tail by simp
    have bound: "j < n" using step.prems(2) Suc by simp
    show ?thesis by (rule step.IH[OF tail' bound])
  qed
qed

corollary comma_unique_path_excludes_interior_fork:
  assumes "comma_unique_literal_path path_length source endpoint"
    "comma_literal_path index source middle" "index < path_length"
    "comma_child middle left" "comma_child middle right" "left \<noteq> right"
  shows False
  using comma_unique_path_interior_no_fork[OF assms(1-3)] assms(4-6) by blast

theorem comma_unique_path_excludes_internal_fork_child:
  assumes unique: "comma_unique_literal_path path_length source endpoint"
    and prefix: "comma_literal_path index source boundary"
    and positive: "0 < index" and bound: "index \<le> path_length"
    and branch: "comma_child fork boundary" "comma_child fork other" "boundary \<noteq> other"
  shows False
proof -
  have short: "index-1 \<le> index" by simp
  obtain previous where before: "comma_literal_path (index-1) source previous"
    and last: "comma_literal_path (index-(index-1)) previous boundary"
    using comma_literal_path_split_at[OF prefix short] by blast
  have one: "comma_literal_path 1 previous boundary" using last positive by simp
  have edge: "comma_child previous boundary"
    using one by (cases rule: comma_literal_path.cases) (auto elim: comma_literal_path.cases)
  have same: "previous = fork" by (rule comma_literal_edge_unique_predecessor[OF edge branch(1)])
  have interior: "index-1 < path_length" using positive bound by arith
  have left: "comma_child previous boundary" by (rule edge)
  have right: "comma_child previous other" using same branch(2) by simp
  show False by (rule comma_unique_path_excludes_interior_fork
    [OF unique before interior left right branch(3)])
qed

lemma comma_boundary_fork_parent:
  assumes p: "2 \<le> p" and a: "2 \<le> a" "a \<le> 9"
  defines "boundary \<equiv> a * 10 ^ p"
    and "fork \<equiv> a * 10 ^ p - 100 + 9 * a"
  shows "comma_child fork (boundary - 1)"
    "comma_child fork boundary"
    "boundary - 1 \<noteq> boundary"
    "comma_parent (boundary - 1) = fork"
    "comma_parent boundary = fork"
proof -
  obtain k where pk: "p = 2 + k" using p by (metis le_add_diff_inverse)
  have positive: "0 < a * 10 ^ k" using a by simp
  obtain q where q: "a * 10 ^ k = Suc q" using positive by (cases "a * 10 ^ k") auto
  have scale: "boundary = 100 * (Suc q)"
    unfolding boundary_def pk power_add using q by (simp add: algebra_simps)
  have fork_base: "fork = 9*a+10*(10*q)"
    using scale by (simp add: fork_def boundary_def power_Suc algebra_simps)
  have digit_cases: "a = 2 \<or> a = 3 \<or> a = 4 \<or> a = 5 \<or>
      a = 6 \<or> a = 7 \<or> a = 8 \<or> a = 9" using a by arith
  have modulo: "(9*a+10*(10*q)) mod 10 = 9*a mod 10" by (rule mod_mult_self2)
  have residue: "fork mod 10 = 10-a"
    using digit_cases fork_base modulo by (elim disjE; simp)
  have decade_positive: "0 < (10::nat)^p" by simp
  have prior: "(a-1)+1 = a" using a by arith
  have previous_sector_end: "boundary = (a-1)*10^p + 10^p"
  proof -
    have "((a-1)+1)*10^p = (a-1)*10^p + 10^p" by (simp only: add_mult_distrib mult_1)
    then show ?thesis unfolding prior boundary_def .
  qed
  have north_lower: "(a-1)*10^p \<le> boundary-1"
    using previous_sector_end decade_positive by arith
  have north_upper: "boundary-1 < ((a-1)+1)*10^p" using scale
    by (simp only: prior boundary_def[symmetric]) simp
  have north_digit: "1 \<le> a-1" "a-1 \<le> 9" using a by arith+
  have north_sector: "comma_sector (a-1) p (boundary-1)"
    unfolding comma_sector_def using north_digit north_lower north_upper by blast
  have zero_lower: "a*10^p \<le> boundary" unfolding boundary_def by simp
  have zero_upper: "boundary < (a+1)*10^p"
    unfolding boundary_def add_mult_distrib using decade_positive by simp
  have zero_sector: "comma_sector a p boundary"
    unfolding comma_sector_def using a zero_lower zero_upper by auto
  have north_step: "boundary-1 = fork + 10*(fork mod 10) + (a-1)"
    using digit_cases fork_base residue scale by (elim disjE; simp add: algebra_simps; arith)
  have zero_step: "boundary = fork + 10*(fork mod 10) + a"
    using digit_cases fork_base residue scale by (elim disjE; simp add: algebra_simps; arith)
  have n: "comma_child fork (boundary - 1)"
    using north_sector north_step by (auto simp: comma_child_def)
  have z: "comma_child fork boundary"
    using zero_sector zero_step by (auto simp: comma_child_def)
  show "comma_child fork (boundary - 1)" by (rule n)
  show "comma_child fork boundary" by (rule z)
  show "boundary - 1 \<noteq> boundary" using scale by simp
  show "comma_parent (boundary - 1) = fork" by (rule comma_child_parent[OF n])
  show "comma_parent boundary = fork" by (rule comma_child_parent[OF z])
qed

ML \<open>
  val checked = @{thms comma_literal_edge_unique_predecessor comma_literal_path_parent_iterate
     comma_literal_path_split_at
    comma_literal_paths_common_target_share_suffix comma_unique_path_interior_no_fork
    comma_unique_path_excludes_interior_fork comma_unique_path_excludes_internal_fork_child
     comma_boundary_fork_parent
  };
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Unique physical predecessor and interior" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Unique physical predecessor and interior"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
