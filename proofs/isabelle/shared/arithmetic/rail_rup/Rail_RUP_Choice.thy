theory Rail_RUP_Choice
  imports Rail_RUP_Nested_Miter
begin

text \<open>A constructive one-per-domain selection. For the one selected
  relation it chooses the escaping word's selector; all other nonempty
  domains choose their first selector. Domains are assumed disjoint here;
  the consecutive-allocation proof must establish that property separately.\<close>

definition rail_pick :: "nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "rail_pick special escaped xs = (if xs = special then escaped else hd xs)"

definition rail_picks :: "nat list list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat set" where
  "rail_picks groups special escaped = rail_pick special escaped ` set groups"

lemma rail_pick_member:
  assumes nonempty: "xs \<noteq> []" and escape: "escaped \<in> set special"
  shows "rail_pick special escaped xs \<in> set xs"
  using assms by (auto simp: rail_pick_def hd_in_set)

lemma rail_picks_unique:
  assumes group: "xs \<in> set groups"
    and nonempty: "\<And>ys. ys \<in> set groups \<Longrightarrow> ys \<noteq> []"
    and disjoint: "\<And>ys zs. ys \<in> set groups \<Longrightarrow> zs \<in> set groups \<Longrightarrow>
      ys \<noteq> zs \<Longrightarrow> set ys \<inter> set zs = {}"
    and escaped: "escaped \<in> set special"
  shows "\<exists>!x. x \<in> set xs \<and> x \<in> rail_picks groups special escaped"
proof -
  have self: "rail_pick special escaped xs \<in> set xs"
    by (rule rail_pick_member[OF nonempty[OF group] escaped])
  have chosen: "rail_pick special escaped xs \<in> rail_picks groups special escaped"
    using group unfolding rail_picks_def by blast
  have only: "\<And>x. x \<in> set xs \<Longrightarrow> x \<in> rail_picks groups special escaped \<Longrightarrow>
      x = rail_pick special escaped xs"
  proof -
    fix x
    assume mem: "x \<in> set xs" and pick: "x \<in> rail_picks groups special escaped"
    obtain ys where yg: "ys \<in> set groups" and x: "x = rail_pick special escaped ys"
      using pick unfolding rail_picks_def by blast
    have ym: "x \<in> set ys"
      using rail_pick_member[OF nonempty[OF yg] escaped] x by simp
    have "xs = ys" using disjoint[OF group yg] mem ym by blast
    then show "x = rail_pick special escaped xs" using x by simp
  qed
  show ?thesis using self chosen only by blast
qed

definition rail_membership_edges :: "nat \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a set \<Rightarrow> (nat \<times> nat) list" where
  "rail_membership_edges bad xs word target =
    map (\<lambda>x. (bad,x)) (filter (\<lambda>x. word x \<in> target) xs)"

lemma rail_membership_edge_iff:
  "(r,x) \<in> set (rail_membership_edges bad xs word target) \<longleftrightarrow>
    r = bad \<and> x \<in> set xs \<and> word x \<in> target"
  unfolding rail_membership_edges_def by auto

lemma rail_escaped_word_avoids_membership_edge:
  assumes escaped: "word x \<notin> target"
  shows "(r,x) \<notin> set (rail_membership_edges bad xs word target)"
  using escaped by (simp add: rail_membership_edge_iff)

text \<open>The source producer allocates consecutive selectors. Connecting
  its exact offsets, ordered words and 256 commitment units to these lists,
  and proving pairwise disjointness of every allocated range, is separate.\<close>

ML \<open>
 val checked = @{thms rail_pick_member rail_picks_unique
   rail_membership_edge_iff rail_escaped_word_avoids_membership_edge};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
