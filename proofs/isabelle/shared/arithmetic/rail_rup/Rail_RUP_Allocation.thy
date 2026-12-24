theory Rail_RUP_Allocation
  imports Rail_RUP_Choice
begin

text \<open>Consecutive one-based allocation after the 256 fixed units. Each
  positive size allocates one nonempty interval; the next starts at its end.\<close>

fun rail_allocate :: "nat \<Rightarrow> nat list \<Rightarrow> nat list list" where
  "rail_allocate start [] = []"
| "rail_allocate start (n # ns) = [start..<start+n] # rail_allocate (start+n) ns"

lemma rail_allocate_above:
  assumes "xs \<in> set (rail_allocate start sizes)" "x \<in> set xs"
  shows "start \<le> x"
  using assms
proof (induction sizes arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons n ns)
  then show ?case by (auto dest: Cons.IH)
qed

lemma rail_allocate_nonempty:
  assumes positive: "\<And>n. n \<in> set sizes \<Longrightarrow> 0 < n"
    and member: "xs \<in> set (rail_allocate start sizes)"
  shows "xs \<noteq> []"
  using positive member
proof (induction sizes arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons n ns)
  then show ?case by auto
qed

lemma rail_allocate_disjoint:
  assumes left: "xs \<in> set (rail_allocate start sizes)"
    and right: "ys \<in> set (rail_allocate start sizes)" and distinct: "xs \<noteq> ys"
  shows "set xs \<inter> set ys = {}"
  using left right distinct
proof (induction sizes arbitrary: start)
  case Nil
  then show ?case by simp
next
  case (Cons n ns)
  have tail: "\<And>zs z. zs \<in> set (rail_allocate (start+n) ns) \<Longrightarrow>
      z \<in> set zs \<Longrightarrow> start+n \<le> z"
    by (rule rail_allocate_above)
  show ?case using Cons.prems Cons.IH[of "start+n"] tail by auto
qed

lemma rail_allocate_separate_prefix:
  assumes "xs \<in> set (rail_allocate (start+n) sizes)"
    and "x \<in> set xs"
  shows "x \<notin> set [start..<start+n]"
  using rail_allocate_above[OF assms] by auto

lemma rail_allocate_choices:
  assumes positive: "\<And>n. n \<in> set sizes \<Longrightarrow> 0 < n"
    and group: "xs \<in> set (rail_allocate start sizes)"
    and escaped: "escaped \<in> set special"
  shows "\<exists>!x. x \<in> set xs \<and>
    x \<in> rail_picks (rail_allocate start sizes) special escaped"
proof (rule rail_picks_unique[OF group _ _ escaped])
  fix ys
  assume "ys \<in> set (rail_allocate start sizes)"
  then show "ys \<noteq> []" by (rule rail_allocate_nonempty[OF positive])
next
  fix ys zs
  assume "ys \<in> set (rail_allocate start sizes)" "zs \<in> set (rail_allocate start sizes)" "ys \<noteq> zs"
  then show "set ys \<inter> set zs = {}" by (rule rail_allocate_disjoint)
qed

text \<open>This captures the allocator's interval schedule, not the parsing
  or source-to-clause equality. Those require a separate producer refinement.\<close>

ML \<open>
 val checked = @{thms rail_allocate_above rail_allocate_nonempty
   rail_allocate_disjoint rail_allocate_separate_prefix rail_allocate_choices};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
