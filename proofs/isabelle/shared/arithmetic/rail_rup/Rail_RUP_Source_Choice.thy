theory Rail_RUP_Source_Choice
  imports Rail_RUP_Allocation
begin

text \<open>Build the chosen selector set from consecutive domains. The
  membership-edge equation and its correspondence to source words are
  explicit premises; this theorem does not authenticate a Python producer.\<close>

theorem rail_source_escape_choices:
  fixes word :: "nat \<Rightarrow> 'a"
  assumes groups: "map fst blocks = rail_allocate start sizes"
    and positive: "\<And>n. n \<in> set sizes \<Longrightarrow> 0 < n"
    and special: "special \<in> set (rail_allocate start sizes)"
    and escaped: "escaped \<in> set special"
    and edges: "\<And>xs ps. (xs,ps) \<in> set blocks \<Longrightarrow>
      \<exists>r target. ps = rail_membership_edges r xs word target \<and>
        (r = selected \<longrightarrow> xs = special \<and> word escaped \<notin> target)"
  shows "\<exists>chosen. (\<forall>(xs,ps) \<in> set blocks. \<exists>!x. x \<in> set xs \<and> x \<in> chosen) \<and>
    (\<forall>(xs,ps) \<in> set blocks. \<forall>y \<in> chosen. (selected,y) \<notin> set ps)"
proof -
  let ?chosen = "rail_picks (rail_allocate start sizes) special escaped"
  have each: "\<And>xs ps. (xs,ps) \<in> set blocks \<Longrightarrow> xs \<in> set (rail_allocate start sizes)"
    using groups by (metis fst_conv image_eqI set_map)
  have unique: "\<And>xs ps. (xs,ps) \<in> set blocks \<Longrightarrow>
      \<exists>!x. x \<in> set xs \<and> x \<in> ?chosen"
    using rail_allocate_choices[OF positive _ escaped] each by blast
  have picked: "escaped \<in> ?chosen"
    using special unfolding rail_picks_def rail_pick_def by force
  have avoids: "\<And>xs ps y. (xs,ps) \<in> set blocks \<Longrightarrow> y \<in> ?chosen \<Longrightarrow>
      (selected,y) \<notin> set ps"
  proof -
    fix xs ps y
    assume block: "(xs,ps) \<in> set blocks" and chosen: "y \<in> ?chosen"
    obtain r target where eq: "ps = rail_membership_edges r xs word target"
      and source: "r = selected \<longrightarrow> xs = special \<and> word escaped \<notin> target"
      using edges[OF block] by blast
    show "(selected,y) \<notin> set ps"
    proof
      assume blocked: "(selected,y) \<in> set ps"
      have parts: "r = selected" "y \<in> set xs" "word y \<in> target"
        using blocked unfolding eq rail_membership_edge_iff by auto
      have xs: "xs = special" and absent: "word escaped \<notin> target"
        using source parts(1) by auto
      have same: "y = escaped"
        using unique[OF block] parts(2) chosen escaped picked xs by blast
      show False using parts(3) absent same by simp
    qed
  qed
  show ?thesis using unique avoids by blast
qed

ML \<open>
 val checked = @{thms rail_source_escape_choices};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
