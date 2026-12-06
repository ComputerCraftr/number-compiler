theory Comma_CRT_MDD_Mux
  imports Comma_CRT_Synchronized.Comma_CRT_Synchronized
begin

text \<open>
An ordered multiplexed response selects a receiving node from the selector's
leaf value. The certificate checks local cofactor edges at the next port.
Its children can be shared across different source and receiving roots.
\<close>

definition comma_crt_mdd_mux_cofactor ::
  "'a comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "comma_crt_mdd_mux_cofactor nodes axis slot root =
    (if root < length nodes then
       (case nodes ! root of Comma_CRT_MDD_Leaf _ \<Rightarrow> Some root
        | Comma_CRT_MDD_Branch later children \<Rightarrow>
            if axis < later then Some root
            else if axis = later \<and> slot < length children then Some (children ! slot)
            else None)
     else None)"

lemma comma_crt_mdd_mux_cofactor_exact:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and lane: "coordinate axis mod radices ! axis = slot"
    and edge: "comma_crt_mdd_mux_cofactor nodes axis slot root = Some child"
  shows "comma_crt_mdd_eval_raw radices nodes coordinate root =
    comma_crt_mdd_eval_raw radices nodes coordinate child"
proof -
  have root: "root < length nodes"
    using edge unfolding comma_crt_mdd_mux_cofactor_def by (auto split: if_splits)
  show ?thesis
  proof (cases "nodes ! root")
    case Comma_CRT_MDD_Leaf
    then have "child = root"
      using root edge by (simp add: comma_crt_mdd_mux_cofactor_def)
    then show ?thesis by simp
  next
    case (Comma_CRT_MDD_Branch later children)
    note binding = this
    show ?thesis
    proof (cases "axis < later")
      case True
      then have "child = root"
        using root edge binding by (simp add: comma_crt_mdd_mux_cofactor_def)
      then show ?thesis by simp
    next
      case False
      then have "axis = later" "child = children ! slot"
        using root edge binding by (auto simp: comma_crt_mdd_mux_cofactor_def split: if_splits)
      then show ?thesis using comma_crt_mdd_eval_raw_branch_selected[OF wf root binding]
        lane by simp
    qed
  qed
qed

definition comma_crt_mdd_mux_pick ::
  "nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat option \<Rightarrow> nat" where
  "comma_crt_mdd_mux_pick fallback arms selected =
    (case selected of None \<Rightarrow> fallback
     | Some key \<Rightarrow> case_option fallback id (map_of arms key))"

definition comma_crt_mdd_mux_exact ::
  "nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_crt_mdd_mux_exact radices nodes selector fallback arms result \<longleftrightarrow>
    (\<forall>coordinate.
      comma_crt_mdd_eval_raw radices nodes coordinate result =
      comma_crt_mdd_eval_raw radices nodes coordinate
        (comma_crt_mdd_mux_pick fallback arms
          (comma_crt_mdd_eval_raw radices nodes coordinate selector)))"

lemma comma_crt_mdd_mux_literal:
  assumes "selector < length nodes"
    and "nodes ! selector = Comma_CRT_MDD_Leaf key"
    and "result = comma_crt_mdd_mux_pick fallback arms (Some key)"
  shows "comma_crt_mdd_mux_exact radices nodes selector fallback arms result"
  using comma_crt_mdd_eval_raw_leaf[OF assms(1,2)] assms(3)
  by (simp add: comma_crt_mdd_mux_exact_def)

definition comma_crt_mdd_mux_support ::
  "nat comma_crt_mdd_node list \<Rightarrow> (nat \<Rightarrow> nat set) \<Rightarrow> bool" where
  "comma_crt_mdd_mux_support nodes support \<longleftrightarrow>
    (\<forall>root < length nodes.
      case nodes ! root of Comma_CRT_MDD_Leaf key \<Rightarrow> key \<in> support root
      | Comma_CRT_MDD_Branch _ children \<Rightarrow>
          (\<forall>child\<in>set children. support child \<subseteq> support root))"

lemma comma_crt_mdd_mux_support_exact:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and support: "comma_crt_mdd_mux_support nodes labels"
    and root: "root < length nodes"
    and selected: "comma_crt_mdd_eval_raw radices nodes coordinate root = Some key"
  shows "key \<in> labels root"
  using root selected
proof (induction root rule: less_induct)
  case (less root)
  have supported: "case nodes ! root of Comma_CRT_MDD_Leaf key \<Rightarrow> key \<in> labels root
      | Comma_CRT_MDD_Branch _ children \<Rightarrow>
          (\<forall>child\<in>set children. labels child \<subseteq> labels root)"
    using support less.prems(1) unfolding comma_crt_mdd_mux_support_def by blast
  show ?case
  proof (cases "nodes ! root")
    case Comma_CRT_MDD_Leaf
    then show ?thesis using supported less.prems
      by (simp add: comma_crt_mdd_eval_raw_leaf)
  next
    case (Comma_CRT_MDD_Branch axis children)
    note binding = this
    note facts = comma_crt_mdd_branch_facts[OF wf less.prems(1) binding]
    let ?slot = "coordinate axis mod radices ! axis"
    let ?child = "children ! ?slot"
    have within: "?slot < length children" using facts(2,3) by simp
    have member: "?child \<in> set children" by (rule nth_mem[OF within])
    have earlier: "?child < root" using facts(4) member by blast
    have eval: "comma_crt_mdd_eval_raw radices nodes coordinate ?child = Some key"
      using comma_crt_mdd_eval_raw_branch_selected[OF wf less.prems(1) binding]
        less.prems(2) by simp
    have "key \<in> labels ?child"
      by (rule less.IH[OF earlier _ eval]) (use earlier less.prems(1) in simp)
    moreover have "labels ?child \<subseteq> labels root" using supported member binding by simp
    ultimately show ?thesis by blast
  qed
qed

lemma comma_crt_mdd_mux_map_of_prune:
  assumes "key \<in> support"
  shows "map_of (filter (\<lambda>arm. fst arm \<in> support) arms) key = map_of arms key"
  using assms by (induction arms) (auto split: prod.splits)

definition comma_crt_mdd_mux_arm_edge ::
  "'a comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> nat) \<Rightarrow> (nat \<times> nat) \<Rightarrow> bool" where
  "comma_crt_mdd_mux_arm_edge nodes axis slot left right \<longleftrightarrow>
    fst left = fst right \<and>
    comma_crt_mdd_mux_cofactor nodes axis slot (snd left) = Some (snd right)"

lemma comma_crt_mdd_mux_map_of_related:
  assumes "list_all2 (comma_crt_mdd_mux_arm_edge nodes axis slot) arms receiving"
  shows "(map_of arms key = None \<and> map_of receiving key = None) \<or>
    (\<exists>root child. map_of arms key = Some root \<and> map_of receiving key = Some child \<and>
      comma_crt_mdd_mux_cofactor nodes axis slot root = Some child)"
  using assms
  by (induction rule: list_all2_induct)
    (auto simp: comma_crt_mdd_mux_arm_edge_def split: prod.splits)

lemma comma_crt_mdd_mux_branch:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and labels: "comma_crt_mdd_mux_support nodes support"
    and axis: "axis < length radices" "0 < radices ! axis"
    and slots: "\<And>slot. slot < radices ! axis \<Longrightarrow> \<exists>s f a r.
        comma_crt_mdd_mux_cofactor nodes axis slot selector = Some s \<and>
        comma_crt_mdd_mux_cofactor nodes axis slot fallback = Some f \<and>
        list_all2 (comma_crt_mdd_mux_arm_edge nodes axis slot)
          (filter (\<lambda>arm. fst arm \<in> support s) arms) a \<and>
        comma_crt_mdd_mux_cofactor nodes axis slot result = Some r \<and>
        s < length nodes \<and>
        comma_crt_mdd_mux_exact radices nodes s f a r"
  shows "comma_crt_mdd_mux_exact radices nodes selector fallback arms result"
  unfolding comma_crt_mdd_mux_exact_def
proof
  fix coordinate
  let ?eval = "comma_crt_mdd_eval_raw radices nodes coordinate"
  let ?slot = "coordinate axis mod radices ! axis"
  have "?slot < radices ! axis" using axis(2) by simp
  then obtain s f a r where select: "comma_crt_mdd_mux_cofactor nodes axis ?slot selector = Some s"
    and default: "comma_crt_mdd_mux_cofactor nodes axis ?slot fallback = Some f"
    and arm: "list_all2 (comma_crt_mdd_mux_arm_edge nodes axis ?slot)
          (filter (\<lambda>arm. fst arm \<in> support s) arms) a"
    and result: "comma_crt_mdd_mux_cofactor nodes axis ?slot result = Some r"
    and s: "s < length nodes"
    and checked: "comma_crt_mdd_mux_exact radices nodes s f a r"
    using slots by blast
  have source_eq: "?eval selector = ?eval s"
    by (rule comma_crt_mdd_mux_cofactor_exact[where coordinate=coordinate, OF wf refl select])
  have default_eq: "?eval fallback = ?eval f"
    by (rule comma_crt_mdd_mux_cofactor_exact[where coordinate=coordinate, OF wf refl default])
  have result_eq: "?eval result = ?eval r"
    by (rule comma_crt_mdd_mux_cofactor_exact[where coordinate=coordinate, OF wf refl result])
  have pick: "?eval (comma_crt_mdd_mux_pick fallback arms (?eval s)) =
      ?eval (comma_crt_mdd_mux_pick f a (?eval s))"
  proof (cases "?eval s")
    case None
    then show ?thesis using default_eq by (simp add: comma_crt_mdd_mux_pick_def)
  next
    case (Some key)
    have present: "key \<in> support s"
      by (rule comma_crt_mdd_mux_support_exact[OF wf labels s Some])
    have unpruned: "map_of (filter (\<lambda>arm. fst arm \<in> support s) arms) key = map_of arms key"
      by (rule comma_crt_mdd_mux_map_of_prune[OF present])
    show ?thesis
      using comma_crt_mdd_mux_map_of_related[OF arm, of key] Some unpruned default_eq
        comma_crt_mdd_mux_cofactor_exact[where coordinate=coordinate and axis=axis, OF wf refl]
      by (auto simp: comma_crt_mdd_mux_pick_def)
  qed
  show "?eval result = ?eval (comma_crt_mdd_mux_pick fallback arms (?eval selector))"
    using checked result_eq source_eq pick by (simp add: comma_crt_mdd_mux_exact_def)
qed

text \<open>
When the next selector port finishes selection, one checked list of local
slot equations suffices. There is no need to publish terminal requests for
the Cartesian product of the preceding ports with this port.
\<close>

definition comma_crt_mdd_mux_leaf_slot ::
  "nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_crt_mdd_mux_leaf_slot nodes axis selector fallback arms result slot \<longleftrightarrow>
    (case comma_crt_mdd_mux_cofactor nodes axis slot selector of
       None \<Rightarrow> False
     | Some child \<Rightarrow> child < length nodes \<and>
         (case nodes ! child of
            Comma_CRT_MDD_Leaf key \<Rightarrow>
              (case comma_crt_mdd_mux_cofactor nodes axis slot
                  (comma_crt_mdd_mux_pick fallback arms (Some key)) of
                 None \<Rightarrow> False
               | Some receiving \<Rightarrow>
                   comma_crt_mdd_mux_cofactor nodes axis slot result = Some receiving)
          | Comma_CRT_MDD_Branch _ _ \<Rightarrow> False))"

lemma comma_crt_mdd_mux_last_port:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and axis: "axis < length radices" "0 < radices ! axis"
    and checked: "list_all (comma_crt_mdd_mux_leaf_slot nodes axis selector fallback arms result)
      [0..<radices ! axis]"
  shows "comma_crt_mdd_mux_exact radices nodes selector fallback arms result"
  unfolding comma_crt_mdd_mux_exact_def
proof
  fix coordinate
  let ?eval = "comma_crt_mdd_eval_raw radices nodes coordinate"
  let ?slot = "coordinate axis mod radices ! axis"
  have "?slot < radices ! axis" using axis(2) by simp
  then have slot: "comma_crt_mdd_mux_leaf_slot nodes axis selector fallback arms result ?slot"
    using checked by (auto simp: list_all_iff)
  then obtain child key target where
      selected: "comma_crt_mdd_mux_cofactor nodes axis ?slot selector = Some child"
    and bound: "child < length nodes"
    and leaf: "nodes ! child = Comma_CRT_MDD_Leaf key"
    and arm: "comma_crt_mdd_mux_cofactor nodes axis ?slot
        (comma_crt_mdd_mux_pick fallback arms (Some key)) = Some target"
    and result: "comma_crt_mdd_mux_cofactor nodes axis ?slot result = Some target"
    unfolding comma_crt_mdd_mux_leaf_slot_def
    by (auto split: option.splits comma_crt_mdd_node.splits)
  have "?eval selector = Some key"
    using comma_crt_mdd_mux_cofactor_exact[where coordinate=coordinate, OF wf refl selected]
      comma_crt_mdd_eval_raw_leaf[where radices=radices and coordinate=coordinate, OF bound leaf] by simp
  then show "?eval result = ?eval (comma_crt_mdd_mux_pick fallback arms (?eval selector))"
    using comma_crt_mdd_mux_cofactor_exact[where coordinate=coordinate, OF wf refl arm]
      comma_crt_mdd_mux_cofactor_exact[where coordinate=coordinate, OF wf refl result] by simp
qed

type_synonym comma_crt_mdd_mux_request = "nat \<times> nat \<times> (nat \<times> nat) list \<times> nat"

definition comma_crt_mdd_mux_request_exact ::
  "nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> comma_crt_mdd_mux_request \<Rightarrow> bool" where
  "comma_crt_mdd_mux_request_exact radices nodes request =
    (case request of (selector,fallback,arms,result) \<Rightarrow>
       comma_crt_mdd_mux_exact radices nodes selector fallback arms result)"

definition comma_crt_mdd_mux_descent ::
  "nat comma_crt_mdd_node list \<Rightarrow> (nat \<Rightarrow> nat set) \<Rightarrow> nat \<Rightarrow>
    comma_crt_mdd_mux_request \<Rightarrow> nat \<times> comma_crt_mdd_mux_request \<Rightarrow> bool" where
  "comma_crt_mdd_mux_descent nodes support axis parent edge =
    (case (parent,edge) of ((selector,fallback,arms,result),(slot,s,f,a,r)) \<Rightarrow>
      comma_crt_mdd_mux_cofactor nodes axis slot selector = Some s \<and>
      comma_crt_mdd_mux_cofactor nodes axis slot fallback = Some f \<and>
      list_all2 (comma_crt_mdd_mux_arm_edge nodes axis slot)
        (filter (\<lambda>arm. fst arm \<in> support s) arms) a \<and>
      comma_crt_mdd_mux_cofactor nodes axis slot result = Some r \<and>
      s < length nodes)"

lemma comma_crt_mdd_mux_branch_indexed:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and labels: "comma_crt_mdd_mux_support nodes support"
    and axis: "axis < length radices" "0 < radices ! axis"
    and keys: "map fst edges = [0..<radices ! axis]"
    and local: "list_all (comma_crt_mdd_mux_descent nodes support axis parent) edges"
    and checked: "list_all (comma_crt_mdd_mux_request_exact radices nodes) (map snd edges)"
  shows "comma_crt_mdd_mux_request_exact radices nodes parent"
proof -
  obtain selector fallback arms result where
    parent: "parent = (selector,fallback,arms,result)"
    by (cases parent) auto
  have "comma_crt_mdd_mux_exact radices nodes selector fallback arms result"
  proof (rule comma_crt_mdd_mux_branch[OF wf labels axis])
    fix slot assume slot: "slot < radices ! axis"
    have "slot \<in> set (map fst edges)" using slot keys by simp
    then obtain child where edge: "(slot,child) \<in> set edges"
      by auto
    obtain s f a r where child: "child = (s,f,a,r)" by (cases child) auto
    have "comma_crt_mdd_mux_descent nodes support axis parent (slot,child)"
      using local edge by (simp add: list_all_iff)
    moreover have "comma_crt_mdd_mux_request_exact radices nodes child"
      using checked edge by (auto simp: list_all_iff)
    ultimately show "\<exists>s f a r.
        comma_crt_mdd_mux_cofactor nodes axis slot selector = Some s \<and>
        comma_crt_mdd_mux_cofactor nodes axis slot fallback = Some f \<and>
        list_all2 (comma_crt_mdd_mux_arm_edge nodes axis slot)
          (filter (\<lambda>arm. fst arm \<in> support s) arms) a \<and>
        comma_crt_mdd_mux_cofactor nodes axis slot result = Some r \<and>
        s < length nodes \<and>
        comma_crt_mdd_mux_exact radices nodes s f a r"
      unfolding parent child comma_crt_mdd_mux_descent_def
        comma_crt_mdd_mux_request_exact_def prod.case
      by blast
  qed
  then show ?thesis by (simp add: parent comma_crt_mdd_mux_request_exact_def)
qed

definition comma_crt_mdd_mux_table_row ::
  "nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> (nat \<Rightarrow> nat set) \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_crt_mdd_mux_table_row radices nodes support root \<longleftrightarrow>
    comma_crt_mdd_node_ordered radices nodes root \<and>
    (case nodes ! root of Comma_CRT_MDD_Leaf key \<Rightarrow> key \<in> support root
     | Comma_CRT_MDD_Branch _ children \<Rightarrow>
         list_all (\<lambda>child. support child \<subseteq> support root) children)"

lemma comma_crt_mdd_mux_table_checked:
  assumes scan: "indices = [0..<length nodes]"
    and check: "list_all (comma_crt_mdd_mux_table_row radices nodes support) indices"
  shows "comma_crt_mdd_table_wellformed radices nodes"
    and "comma_crt_mdd_mux_support nodes support"
  using scan check by (auto simp: list_all_iff comma_crt_mdd_mux_table_row_def
    comma_crt_mdd_table_wellformed_def comma_crt_mdd_mux_support_def
    split: comma_crt_mdd_node.splits)

lemma comma_crt_mdd_mux_typed_response:
  assumes mux: "comma_crt_mdd_mux_request_exact radices nodes (selector,fallback,arms,result)"
    and selected: "comma_crt_mdd_eval_raw radices nodes coordinate selector = Some key"
    and receiving: "map_of arms key = Some child"
    and source: "map_option decode (comma_crt_mdd_eval_raw radices nodes coordinate result) = parent"
    and target: "map_option decode (comma_crt_mdd_eval_raw radices nodes coordinate child) = output"
  shows "parent = output"
proof -
  have "comma_crt_mdd_eval_raw radices nodes coordinate result =
      comma_crt_mdd_eval_raw radices nodes coordinate child"
    using mux selected receiving unfolding comma_crt_mdd_mux_request_exact_def
      comma_crt_mdd_mux_exact_def comma_crt_mdd_mux_pick_def by auto
  then show ?thesis using source target by simp
qed

lemma comma_crt_mdd_mux_guarded_edge:
  assumes wf: "comma_crt_mdd_table_wellformed radices nodes"
    and axis: "axis < 4"
    and lanes: "masks ! axis = set slots"
    and local: "list_all (\<lambda>slot. slot < radices ! axis \<and>
      comma_crt_mdd_mux_cofactor nodes axis slot root = Some child) slots"
    and inside: "c \<in> comma_crt_box masks"
  shows "comma_crt_mdd_eval_raw radices nodes (comma_crt_axis c) root =
    comma_crt_mdd_eval_raw radices nodes (comma_crt_axis c) child"
proof -
  have "comma_crt_axis c axis \<in> set slots"
    using comma_crt_box_lane[OF inside axis] lanes by simp
  then have bound: "comma_crt_axis c axis < radices ! axis"
    and edge: "comma_crt_mdd_mux_cofactor nodes axis (comma_crt_axis c axis) root = Some child"
    using local by (auto simp: list_all_iff)
  have mod: "comma_crt_axis c axis mod radices ! axis = comma_crt_axis c axis"
    by (rule mod_less[OF bound])
  show ?thesis
    by (rule comma_crt_mdd_mux_cofactor_exact[where coordinate="comma_crt_axis c", OF wf mod edge])
qed

ML \<open>
  val checked = @{thms comma_crt_mdd_mux_cofactor_exact comma_crt_mdd_mux_literal
    comma_crt_mdd_mux_support_exact comma_crt_mdd_mux_branch comma_crt_mdd_mux_last_port
    comma_crt_mdd_mux_branch_indexed comma_crt_mdd_mux_table_checked
    comma_crt_mdd_mux_guarded_edge comma_crt_mdd_mux_typed_response};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered CRT mux cofactor rules" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT mux certificate depends on an oracle or skipped proof";
\<close>

ML_file "../comma_crt_mdd/crt_mdd_arena.ML"
ML_file "crt_mdd_mux_replay.ML"


local_setup \<open>fn lthy =>
  let
    val arena = Comma_CRT_MDD_Arena.create [2,3]
    val roots = Comma_CRT_MDD_Arena.seed_prefix arena
      [Comma_CRT_MDD_Arena.Seed_Leaf 0, Comma_CRT_MDD_Arena.Seed_Leaf 1, Comma_CRT_MDD_Arena.Seed_Leaf 4, Comma_CRT_MDD_Arena.Seed_Leaf 5,
       Comma_CRT_MDD_Arena.Seed_Branch (1,[0,1,0]), Comma_CRT_MDD_Arena.Seed_Branch (1,[1,0,1]),
       Comma_CRT_MDD_Arena.Seed_Branch (0,[4,5])]
    fun root i = nth roots i
    val bindings = [(0,root 2),(1,root 3)]
    val changed = [(0,root 3),(1,root 2)]
    fun issue source arms = Comma_CRT_MDD_Arena.bind_action_to_action arena (root source) (root 2) arms
    val leaf = issue 1 bindings
    val selected = issue 6 bindings
    val mutant = issue 6 changed
    val ({check,stats,...},scope) = Comma_CRT_MDD_Mux_Replay.make "comma_test_mux" arena lthy
    val remaining = Unsynchronized.ref 7
    fun reserve () = if !remaining > 0 then remaining := !remaining - 1
      else error "Mux smoke exceeded its structural claim budget"
    fun prove source arms =
      check reserve (source, 2, map (apsnd (Comma_CRT_MDD_Arena.action_index arena)) arms)
    val literal = prove 1 bindings
    val ordered = prove 6 bindings
    val first = stats ()
    val ordered_again = prove 6 bindings
    val later = stats ()
    val changed_order = prove 6 changed
    val _ = if Comma_CRT_MDD_Arena.action_index arena leaf = 3 andalso
      Comma_CRT_MDD_Arena.action_index arena selected <> Comma_CRT_MDD_Arena.action_index arena mutant andalso
      not (Thm.eq_thm_prop (ordered,changed_order)) andalso
      Thm.eq_thm_prop (ordered,ordered_again) andalso
      #claims first = 4 andalso #last_ports first = 2 andalso #hits later = #hits first + 1
      then () else error "Mux smoke lost the ordered selector or issued its reused claim again"
  in #2 (Local_Theory.note ((Binding.name "comma_crt_mux_checked_smoke", []),
    [literal,ordered,changed_order]) scope) end
\<close>

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "checked CRT mux replay" @{thms comma_crt_mux_checked_smoke};
\<close>

end
