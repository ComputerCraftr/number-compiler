theory Rail_RUP_Indexed_Encoding
  imports "Rail_RUP_Soundness.Rail_RUP_Source_Choice"
begin

definition rail_shared_anchor_rows ::
  "'a list list \<Rightarrow> 'a list list \<Rightarrow> 'a list list \<Rightarrow>
    ('a list \<times> 'a list) \<Rightarrow> ('a list \<times> 'a list) list" where
  "rail_shared_anchor_rows anchor entry image prefix =
    zip entry anchor @ zip image anchor @ [prefix]"

lemma rail_shared_anchor_rows_length:
  assumes "length entry = length anchor" "length image = length anchor"
  shows "length (rail_shared_anchor_rows anchor entry image prefix) =
    2 * length anchor + 1"
  using assms by (simp add: rail_shared_anchor_rows_def)

lemma rail_shared_anchor_rows_expand:
  "rail_shared_anchor_rows anchor entry image prefix =
    zip entry anchor @ zip image anchor @ [prefix]"
  by (simp add: rail_shared_anchor_rows_def)

text \<open>Rows pair ordered source words with their target words. A single
  selector domain is allocated for each row, after the 256 commitment units
  and the domain choosing a bad row. Only source words already in that row's
  target generate negative pair clauses.\<close>

lemma rail_allocate_length:
  "length (rail_allocate start sizes) = length sizes"
  by (induction sizes arbitrary: start) auto

lemma rail_allocate_nth_interval:
  assumes "i < length sizes"
  shows "rail_allocate start sizes ! i =
    [start + sum_list (take i sizes)..<start + sum_list (take (Suc i) sizes)]"
  using assms
proof (induction sizes arbitrary: start i)
  case Nil
  then show ?case by simp
next
  case (Cons n ns)
  then show ?case
  proof (cases i)
    case 0
    then show ?thesis by simp
  next
    case (Suc j)
    have bound: "j < length ns" using Cons.prems Suc by simp
    have tail: "rail_allocate (start+n) ns ! j =
      [start+n + sum_list (take j ns)..<start+n + sum_list (take (Suc j) ns)]"
      by (rule Cons.IH[OF bound])
    show ?thesis using tail Suc by (simp add: add.assoc)
  qed
qed

definition rail_row_sizes :: "('a list \<times> 'a list) list \<Rightarrow> nat list" where
  "rail_row_sizes rows = map (\<lambda>row. length (fst row)) rows"

definition rail_index_bad :: "('a list \<times> 'a list) list \<Rightarrow> nat list" where
  "rail_index_bad rows = [257..<257 + length rows]"

definition rail_index_groups :: "('a list \<times> 'a list) list \<Rightarrow> nat list list" where
  "rail_index_groups rows = rail_allocate (257 + length rows) (rail_row_sizes rows)"

definition rail_row_base :: "('a list \<times> 'a list) list \<Rightarrow> nat \<Rightarrow> nat" where
  "rail_row_base rows i = 257 + length rows + sum_list (take i (rail_row_sizes rows))"

definition rail_index_blocks :: "('a list \<times> 'a list) list \<Rightarrow>
    (nat list \<times> (nat \<times> nat) list) list" where
  "rail_index_blocks rows = map (\<lambda>i.
    (rail_index_groups rows ! i,
     rail_membership_edges (257+i) (rail_index_groups rows ! i)
       (\<lambda>x. fst (rows ! i) ! (x - rail_row_base rows i)) (set (snd (rows ! i)))))
    [0..<length rows]"

lemma rail_index_groups_length:
  "length (rail_index_groups rows) = length rows"
  by (simp add: rail_index_groups_def rail_row_sizes_def rail_allocate_length)

lemma rail_index_group_interval:
  assumes ix: "i < length rows"
  shows "rail_index_groups rows ! i =
    [rail_row_base rows i..<rail_row_base rows i + length (fst (rows ! i))]"
proof -
  have bound: "i < length (rail_row_sizes rows)" using ix by (simp add: rail_row_sizes_def)
  have take: "sum_list (take (Suc i) (rail_row_sizes rows)) =
      sum_list (take i (rail_row_sizes rows)) + length (fst (rows ! i))"
    using bound ix by (simp add: take_Suc_conv_app_nth rail_row_sizes_def)
  show ?thesis using rail_allocate_nth_interval[OF bound, of "257 + length rows"] take
    unfolding rail_index_groups_def rail_row_base_def by (simp add: add.assoc)
qed

lemma rail_index_blocks_groups:
  "map fst (rail_index_blocks rows) = rail_index_groups rows"
proof (rule nth_equalityI)
  show "length (map fst (rail_index_blocks rows)) = length (rail_index_groups rows)"
    by (simp add: rail_index_blocks_def rail_index_groups_length)
next
  fix j
  assume bound: "j < length (map fst (rail_index_blocks rows))"
  have j: "j < length rows" using bound by (simp add: rail_index_blocks_def)
  show "map fst (rail_index_blocks rows) ! j = rail_index_groups rows ! j"
    using j by (simp add: rail_index_blocks_def)
qed

lemma rail_indexed_escape_model:
  assumes nonempty: "\<And>i. i < length rows \<Longrightarrow> fst (rows ! i) \<noteq> []"
    and ix: "i < length rows"
    and k: "k < length (fst (rows ! i))"
    and outside: "fst (rows ! i) ! k \<notin> set (snd (rows ! i))"
  shows "\<exists>v. rup_model v (rail_nested_miter bits (rail_index_bad rows) (rail_index_blocks rows))"
proof -
  let ?bad = "rail_index_bad rows"
  let ?groups = "rail_index_groups rows"
  let ?blocks = "rail_index_blocks rows"
  let ?selected = "257+i"
  let ?special = "?groups ! i"
  let ?escaped = "rail_row_base rows i + k"
  let ?chosen = "rail_picks ?groups ?special ?escaped"
  let ?v = "rail_escape_value bits ?bad ?selected ?chosen"
  have group_len: "length ?groups = length rows" by (rule rail_index_groups_length)
  have group_bound: "i < length ?groups" using ix group_len by simp
  have special: "?special \<in> set ?groups" by (rule nth_mem[OF group_bound])
  have escaped: "?escaped \<in> set ?special"
    using rail_index_group_interval[OF ix] k by simp
  have selected: "?selected \<in> set ?bad" using ix by (simp add: rail_index_bad_def)
  have positive: "\<And>n. n \<in> set (rail_row_sizes rows) \<Longrightarrow> 0 < n"
  proof -
    fix n
    assume member: "n \<in> set (rail_row_sizes rows)"
    obtain j where bound: "j < length rows" and size: "n = length (fst (rows ! j))"
      using member unfolding rail_row_sizes_def by (auto simp: in_set_conv_nth)
    have row_nonempty: "fst (rows ! j) \<noteq> []" by (rule nonempty[OF bound])
    show "0 < n" using row_nonempty size by (cases "fst (rows ! j)") auto
  qed
  have allocated: "?groups = rail_allocate (257 + length rows) (rail_row_sizes rows)"
    by (simp add: rail_index_groups_def)
  have unique: "\<And>xs ps. (xs,ps) \<in> set ?blocks \<Longrightarrow> \<exists>!x. x \<in> set xs \<and> x \<in> ?chosen"
  proof -
    fix xs ps
    assume pair: "(xs,ps) \<in> set ?blocks"
    have mem: "xs \<in> set ?groups" using pair rail_index_blocks_groups[of rows]
      by (metis fst_conv image_eqI set_map)
    show "\<exists>!x. x \<in> set xs \<and> x \<in> ?chosen"
      using rail_allocate_choices[OF positive _ escaped] mem allocated by simp
  qed
  have pick: "?escaped \<in> ?chosen"
    using special unfolding rail_picks_def rail_pick_def by force
  have bad_bounds: "\<And>x. x \<in> set ?bad \<Longrightarrow> 256 < x"
    by (simp add: rail_index_bad_def)
  have block_member: "\<And>xs ps. (xs,ps) \<in> set ?blocks \<Longrightarrow> xs \<in> set ?groups"
    using rail_index_blocks_groups[of rows] by (metis fst_conv image_eqI set_map)
  have lower: "\<And>xs ps x. (xs,ps) \<in> set ?blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> 257 + length rows \<le> x"
    using block_member rail_allocate_above unfolding rail_index_groups_def by blast
  have bounds: "\<And>xs ps x. (xs,ps) \<in> set ?blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> 256 < x"
  proof -
    fix xs ps x
    assume block: "(xs,ps) \<in> set ?blocks" and mem: "x \<in> set xs"
    show "256 < x" using lower[OF block mem] by arith
  qed
  have separate: "\<And>xs ps x. (xs,ps) \<in> set ?blocks \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<notin> set ?bad"
  proof -
    fix xs ps x
    assume block: "(xs,ps) \<in> set ?blocks" and mem: "x \<in> set xs"
    show "x \<notin> set ?bad" using lower[OF block mem] unfolding rail_index_bad_def by simp
  qed
  have typed: "\<And>xs ps x y. (xs,ps) \<in> set ?blocks \<Longrightarrow> (x,y) \<in> set ps \<Longrightarrow> x \<in> set ?bad \<and> y \<in> set xs"
    unfolding rail_index_blocks_def rail_index_bad_def by (auto simp: rail_membership_edge_iff)
  have avoid: "\<And>xs ps y. (xs,ps) \<in> set ?blocks \<Longrightarrow> y \<in> ?chosen \<Longrightarrow> (?selected,y) \<notin> set ps"
  proof -
    fix xs ps y
    assume block: "(xs,ps) \<in> set ?blocks" and chosen: "y \<in> ?chosen"
    obtain j where j: "j < length rows" and eq: "xs = ?groups ! j"
      "ps = rail_membership_edges (257+j) (?groups ! j)
        (\<lambda>x. fst (rows ! j) ! (x - rail_row_base rows j)) (set (snd (rows ! j)))"
      using block unfolding rail_index_blocks_def by auto
    show "(?selected,y) \<notin> set ps"
    proof
      assume bad_pair: "(?selected,y) \<in> set ps"
      have j_eq: "j = i" and y: "y \<in> set xs"
        and target: "fst (rows ! j) ! (y - rail_row_base rows j) \<in> set (snd (rows ! j))"
        using bad_pair eq by (auto simp: rail_membership_edge_iff)
      have xs: "xs = ?special" using eq(1) j_eq by simp
      have "y = ?escaped" using unique[OF block] chosen y escaped pick xs by blast
      then show False using target outside j_eq by simp
    qed
  qed
  have model: "rup_model ?v (rail_nested_miter bits ?bad ?blocks)"
    using rail_commitment_model rail_bad_domain_model[OF selected bad_bounds]
      rail_blocks_model[OF bounds separate unique bad_bounds typed avoid]
    unfolding rail_nested_miter_def rup_model_def by auto
  show ?thesis using model by blast
qed

theorem rail_indexed_unsat_inclusion:
  assumes nonempty: "\<And>i. i < length rows \<Longrightarrow> fst (rows ! i) \<noteq> []"
    and unsat: "\<And>v. \<not> rup_model v (rail_nested_miter bits (rail_index_bad rows) (rail_index_blocks rows))"
  shows "\<forall>i<length rows. set (fst (rows ! i)) \<subseteq> set (snd (rows ! i))"
proof (intro allI impI subsetI)
  fix i w
  assume ix: "i < length rows" and member: "w \<in> set (fst (rows ! i))"
  show "w \<in> set (snd (rows ! i))"
  proof (rule ccontr)
    assume outside: "w \<notin> set (snd (rows ! i))"
    obtain k where k: "k < length (fst (rows ! i))" and w: "fst (rows ! i) ! k = w"
      using member by (auto simp: in_set_conv_nth)
    have escaped: "fst (rows ! i) ! k \<notin> set (snd (rows ! i))"
      using outside w by simp
    have exists_model: "\<exists>v. rup_model v (rail_nested_miter bits (rail_index_bad rows) (rail_index_blocks rows))"
      by (rule rail_indexed_escape_model[OF nonempty ix k escaped])
    obtain v where model: "rup_model v (rail_nested_miter bits (rail_index_bad rows) (rail_index_blocks rows))"
      using exists_model by blast
    show False using unsat[of v] model by blast
  qed
qed

text \<open>The indexed miter is a mathematical definition. Equality with any
  imported CNF, source row generation, physical entry and driver closure are
  separate obligations. The commitment bits are present but their hash
  semantics are not assumed or proved here.\<close>

ML \<open>
 val checked = @{thms rail_shared_anchor_rows_length rail_shared_anchor_rows_expand
   rail_allocate_length rail_allocate_nth_interval rail_index_groups_length
   rail_index_group_interval rail_index_blocks_groups rail_indexed_escape_model
   rail_indexed_unsat_inclusion};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
