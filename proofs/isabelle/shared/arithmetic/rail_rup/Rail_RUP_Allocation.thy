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
proof -
  have property: "(\<forall>n \<in> set sizes. 0 < n) \<Longrightarrow>
      xs \<in> set (rail_allocate start sizes) \<Longrightarrow> xs \<noteq> []"
  proof (induction sizes arbitrary: start)
    case Nil
    then show ?case by simp
  next
    case (Cons n ns)
    have head_pos: "0 < n" using Cons.prems(1) by simp
    have tail_pos: "\<forall>k \<in> set ns. 0 < k" using Cons.prems(1) by simp
    have head_mem: "start \<in> set [start..<start+n]" using head_pos by simp
    have head_nonempty: "[start..<start+n] \<noteq> []" using head_mem by auto
    have tail_nonempty: "xs \<in> set (rail_allocate (start+n) ns) \<Longrightarrow> xs \<noteq> []"
      by (rule Cons.IH[OF tail_pos])
    have cases: "xs = [start..<start+n] \<or> xs \<in> set (rail_allocate (start+n) ns)"
      using Cons.prems(2) by simp
    from cases show ?case
    proof
      assume eq: "xs = [start..<start+n]"
      show ?thesis by (subst eq, rule head_nonempty)
    next
      assume mem: "xs \<in> set (rail_allocate (start+n) ns)"
      show ?thesis by (rule tail_nonempty[OF mem])
    qed
  qed
  show ?thesis using property positive member by blast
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
  have apart: "\<And>zs. zs \<in> set (rail_allocate (start+n) ns) \<Longrightarrow>
      set [start..<start+n] \<inter> set zs = {}"
  proof -
    fix zs
    assume mem: "zs \<in> set (rail_allocate (start+n) ns)"
    have ge: "set zs \<subseteq> {start+n..}" using tail[OF mem] by auto
    show "set [start..<start+n] \<inter> set zs = {}" using ge by auto
  qed
  have xcase: "xs = [start..<start+n] \<or> xs \<in> set (rail_allocate (start+n) ns)"
    using Cons.prems(1) by simp
  have ycase: "ys = [start..<start+n] \<or> ys \<in> set (rail_allocate (start+n) ns)"
    using Cons.prems(2) by simp
  show ?case using xcase ycase Cons.prems(3) Cons.IH[of "start+n"] apart
    by (metis Int_commute)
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
  assume allocated: "ys \<in> set (rail_allocate start sizes)"
  show "ys \<noteq> []" by (rule rail_allocate_nonempty[OF positive allocated])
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
