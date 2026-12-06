theory Comma_Symbolic_Future_Certificate
  imports Comma_Symbolic_Future_Graph.Comma_Symbolic_Future_Graph
begin

text \<open>A finite graph request carries an opaque class key, its Live bit, and
the two ordered optional successor slots.  The checker validates that this is
a finite closed graph, that every Live row has exactly one Live slot, and
dead-branch termination is checked separately.  This graph certificate
does not authenticate a key or a row against a physical source; that is the
separate responsibility of the source-lift contract.\<close>

record 'a comma_future_class_row =
  comma_future_class_key :: 'a
  comma_future_class_live :: bool
  comma_future_class_slots :: "'a option \<times> 'a option"

definition comma_future_class_states :: "'a comma_future_class_row list \<Rightarrow> 'a set" where
  "comma_future_class_states rows = set (map comma_future_class_key rows)"

definition comma_future_class_live_states :: "'a comma_future_class_row list \<Rightarrow> 'a set" where
  "comma_future_class_live_states rows =
    set (map comma_future_class_key (filter comma_future_class_live rows))"

definition comma_future_class_lookup ::
  "'a comma_future_class_row list \<Rightarrow> 'a \<Rightarrow> (bool \<times> ('a option \<times> 'a option)) option" where
  "comma_future_class_lookup rows q =
    map_of (map (\<lambda>row. (comma_future_class_key row,
      (comma_future_class_live row, comma_future_class_slots row))) rows) q"

definition comma_future_class_children ::
  "'a comma_future_class_row list \<Rightarrow> 'a \<Rightarrow> 'a option \<times> 'a option" where
  "comma_future_class_children rows q =
    (case comma_future_class_lookup rows q of
      None \<Rightarrow> (None, None)
    | Some (_, slots) \<Rightarrow> slots)"

definition comma_future_option_in :: "'a set \<Rightarrow> 'a option \<Rightarrow> bool" where
  "comma_future_option_in states target =
    (case target of None \<Rightarrow> True | Some q \<Rightarrow> q \<in> states)"

definition comma_future_option_outside :: "'a set \<Rightarrow> 'a option \<Rightarrow> bool" where
  "comma_future_option_outside live target =
    (case target of None \<Rightarrow> True | Some q \<Rightarrow> q \<notin> live)"

definition comma_future_class_live_slots ::
  "'a set \<Rightarrow> ('a \<Rightarrow> 'a option \<times> 'a option) \<Rightarrow> 'a \<Rightarrow> nat list" where
  "comma_future_class_live_slots live children q =
    filter (\<lambda>slot. case comma_future_edge children q slot of
      None \<Rightarrow> False | Some r \<Rightarrow> r \<in> live) [0, 1]"

definition comma_future_class_rows_shape ::
  "'a comma_future_class_row list \<Rightarrow> bool" where
  "comma_future_class_rows_shape rows \<longleftrightarrow>
    distinct (map comma_future_class_key rows) \<and>
    (\<forall>q\<in>comma_future_class_states rows.
      (case comma_future_class_children rows q of (left, right) \<Rightarrow>
        comma_future_option_in (comma_future_class_states rows) left \<and>
        comma_future_option_in (comma_future_class_states rows) right)) \<and>
    (\<forall>q\<in>comma_future_class_states rows - comma_future_class_live_states rows.
      (case comma_future_class_children rows q of (left, right) \<Rightarrow>
        comma_future_option_outside (comma_future_class_live_states rows) left \<and>
        comma_future_option_outside (comma_future_class_live_states rows) right)) \<and>
    (\<forall>q\<in>comma_future_class_live_states rows.
      length (comma_future_class_live_slots (comma_future_class_live_states rows)
        (comma_future_class_children rows) q) = 1)"


lemma comma_future_class_live_slots_exact:
  assumes one: "length (comma_future_class_live_slots live children q) = 1"
  shows "\<exists>!slot. slot < 2 \<and>
    (\<exists>r\<in>live. comma_future_edge children q slot = Some r)"
proof -
  let ?selected = "\<lambda>slot. slot < 2 \<and>
    (\<exists>r\<in>live. comma_future_edge children q slot = Some r)"
  have slot_live:
    "(case comma_future_edge children q slot of None \<Rightarrow> False | Some r \<Rightarrow> r \<in> live) =
      (\<exists>r\<in>live. comma_future_edge children q slot = Some r)" for slot
    by (cases "comma_future_edge children q slot") auto
  let ?live_at = "\<lambda>slot. \<exists>r\<in>live. comma_future_edge children q slot = Some r"
  have length_one: "length (filter ?live_at [0,Suc 0]) = 1"
    using one by (simp add: comma_future_class_live_slots_def slot_live)
  have one_branch: "(?live_at 0 \<and> \<not> ?live_at (Suc 0)) \<or>
      (\<not> ?live_at 0 \<and> ?live_at (Suc 0))"
    using length_one by (cases "?live_at 0"; cases "?live_at (Suc 0)") simp_all
  have exclusive:
    "(?selected 0 \<and> \<not> ?selected 1) \<or>
      (\<not> ?selected 0 \<and> ?selected 1)"
    using one_branch by (simp add: One_nat_def)
  show ?thesis
  proof (rule disjE[OF exclusive])
    assume branch: "?selected 0 \<and> \<not> ?selected 1"
    note selected = branch[THEN conjunct1] and other = branch[THEN conjunct2]
    show ?thesis
    proof (rule ex1I[of _ 0])
      show "?selected 0" by (rule selected)
    next
      fix slot
      assume slot_selected: "?selected slot"
      have "slot = 0 \<or> slot = 1" using slot_selected by arith
      then show "slot = 0" using slot_selected other by auto
    qed
  next
    assume branch: "\<not> ?selected 0 \<and> ?selected 1"
    note other = branch[THEN conjunct1] and selected = branch[THEN conjunct2]
    show ?thesis
    proof (rule ex1I[of _ 1])
      show "?selected 1" by (rule selected)
    next
      fix slot
      assume slot_selected: "?selected slot"
      have "slot = 0 \<or> slot = 1" using slot_selected by arith
      then show "slot = 1" using slot_selected other by auto
    qed
  qed
qed

lemma comma_future_class_rows_shape_graph_facts:
  assumes checked: "comma_future_class_rows_shape rows"
  shows finite_states: "finite (comma_future_class_states rows)"
    and live_admitted: "comma_future_class_live_states rows \<subseteq> comma_future_class_states rows"
    and edge_closed: "q \<in> comma_future_class_states rows \<Longrightarrow>
      comma_future_edge (comma_future_class_children rows) q slot = Some r \<Longrightarrow>
      r \<in> comma_future_class_states rows"
    and dead_closed: "q \<in> comma_future_class_states rows - comma_future_class_live_states rows \<Longrightarrow>
      comma_future_edge (comma_future_class_children rows) q slot = Some r \<Longrightarrow>
      r \<notin> comma_future_class_live_states rows"
    and live_slot: "q \<in> comma_future_class_live_states rows \<Longrightarrow>
      \<exists>!slot. slot < 2 \<and>
        (\<exists>r\<in>comma_future_class_live_states rows.
          comma_future_edge (comma_future_class_children rows) q slot = Some r)"

proof -
  have checked_body:
    "distinct (map comma_future_class_key rows) \<and>
      (\<forall>q\<in>comma_future_class_states rows.
        (case comma_future_class_children rows q of (left, right) \<Rightarrow>
          comma_future_option_in (comma_future_class_states rows) left \<and>
          comma_future_option_in (comma_future_class_states rows) right)) \<and>
      (\<forall>q\<in>comma_future_class_states rows - comma_future_class_live_states rows.
        (case comma_future_class_children rows q of (left, right) \<Rightarrow>
          comma_future_option_outside (comma_future_class_live_states rows) left \<and>
          comma_future_option_outside (comma_future_class_live_states rows) right)) \<and>
      (\<forall>q\<in>comma_future_class_live_states rows.
        length (comma_future_class_live_slots (comma_future_class_live_states rows)
          (comma_future_class_children rows) q) = 1)"
    using checked unfolding comma_future_class_rows_shape_def by assumption
  have closed_all: "\<forall>q\<in>comma_future_class_states rows.
      (case comma_future_class_children rows q of (left, right) \<Rightarrow>
        comma_future_option_in (comma_future_class_states rows) left \<and>
        comma_future_option_in (comma_future_class_states rows) right)"
    by (rule checked_body[THEN conjunct2, THEN conjunct1])
  have dead_slots_all: "\<forall>q\<in>comma_future_class_states rows - comma_future_class_live_states rows.
      (case comma_future_class_children rows q of (left, right) \<Rightarrow>
        comma_future_option_outside (comma_future_class_live_states rows) left \<and>
        comma_future_option_outside (comma_future_class_live_states rows) right)"
    by (rule checked_body[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  have live_count_all: "\<forall>q\<in>comma_future_class_live_states rows.
      length (comma_future_class_live_slots (comma_future_class_live_states rows)
        (comma_future_class_children rows) q) = 1"
    by (rule checked_body[THEN conjunct2, THEN conjunct2, THEN conjunct2])
  have closed: "\<And>q. q \<in> comma_future_class_states rows \<Longrightarrow>
      (case comma_future_class_children rows q of (left, right) \<Rightarrow>
        comma_future_option_in (comma_future_class_states rows) left \<and>
        comma_future_option_in (comma_future_class_states rows) right)"
    by (rule bspec[OF closed_all]) assumption
  have dead_slots: "\<And>q. q \<in> comma_future_class_states rows - comma_future_class_live_states rows \<Longrightarrow>
      (case comma_future_class_children rows q of (left, right) \<Rightarrow>
        comma_future_option_outside (comma_future_class_live_states rows) left \<and>
        comma_future_option_outside (comma_future_class_live_states rows) right)"
    by (rule bspec[OF dead_slots_all]) assumption
  have live_count: "\<And>q. q \<in> comma_future_class_live_states rows \<Longrightarrow>
      length (comma_future_class_live_slots (comma_future_class_live_states rows)
        (comma_future_class_children rows) q) = 1"
    by (rule bspec[OF live_count_all]) assumption
  show "finite (comma_future_class_states rows)" by (simp add: comma_future_class_states_def)
  show "comma_future_class_live_states rows \<subseteq> comma_future_class_states rows"
    by (auto simp: comma_future_class_live_states_def comma_future_class_states_def)
  show "q \<in> comma_future_class_states rows \<Longrightarrow>
      comma_future_edge (comma_future_class_children rows) q slot = Some r \<Longrightarrow>
      r \<in> comma_future_class_states rows"
  proof -
    fix q slot r
    assume q: "q \<in> comma_future_class_states rows"
      and edge: "comma_future_edge (comma_future_class_children rows) q slot = Some r"
    obtain left right where slots: "comma_future_class_children rows q = (left,right)"
      by (cases "comma_future_class_children rows q") blast
    show "r \<in> comma_future_class_states rows"
      using closed[OF q] edge unfolding slots comma_future_option_in_def comma_future_edge_def
      by (auto split: if_splits option.splits)
  qed
  have outside_edge: "\<And>q slot r. q \<in> comma_future_class_states rows - comma_future_class_live_states rows \<Longrightarrow>
      comma_future_edge (comma_future_class_children rows) q slot = Some r \<Longrightarrow>
      r \<notin> comma_future_class_live_states rows"
  proof -
    fix q slot r
    assume qdead: "q \<in> comma_future_class_states rows - comma_future_class_live_states rows"
      and edge: "comma_future_edge (comma_future_class_children rows) q slot = Some r"
    obtain left right where slots: "comma_future_class_children rows q = (left,right)"
      by (cases "comma_future_class_children rows q") blast
    show "r \<notin> comma_future_class_live_states rows"
      using dead_slots[OF qdead] edge unfolding slots comma_future_option_outside_def comma_future_edge_def
      by (auto split: if_splits option.splits)
  qed
  show "q \<in> comma_future_class_states rows - comma_future_class_live_states rows \<Longrightarrow>
      comma_future_edge (comma_future_class_children rows) q slot = Some r \<Longrightarrow>
      r \<notin> comma_future_class_live_states rows"
    by (rule outside_edge)
  show "q \<in> comma_future_class_live_states rows \<Longrightarrow>
      \<exists>!slot. slot < 2 \<and>
        (\<exists>r\<in>comma_future_class_live_states rows.
          comma_future_edge (comma_future_class_children rows) q slot = Some r)"
  proof -
    fix q
    assume q: "q \<in> comma_future_class_live_states rows"
    have exact_length: "length (comma_future_class_live_slots
        (comma_future_class_live_states rows) (comma_future_class_children rows) q) = 1"
      by (rule live_count[OF q])
    show "\<exists>!slot. slot < 2 \<and>
        (\<exists>r\<in>comma_future_class_live_states rows.
          comma_future_edge (comma_future_class_children rows) q slot = Some r)"
      by (rule comma_future_class_live_slots_exact[OF exact_length])
  qed

qed

text \<open>The table checker is deliberately only a graph-shape check.  A
physical source must still prove each ordered slot projection through
comma\_symbolic\_future\_source.source\_slots\_exact.\<close>

definition comma_future_ordered_slot_projection ::
  "('a \<Rightarrow> 'b) \<Rightarrow> ('a option \<times> 'a option) \<Rightarrow>
    ('b option \<times> 'b option) \<Rightarrow> bool" where
  "comma_future_ordered_slot_projection class_of physical abstract =
    (map_option class_of (fst physical) = fst abstract \<and>
     map_option class_of (snd physical) = snd abstract)"

lemma comma_future_changed_order_rejected_by_projection:
  assumes different: "left \<noteq> right"
  shows "\<not> comma_future_ordered_slot_projection id
    (Some left, Some right) (Some right, Some left)"
  using different unfolding comma_future_ordered_slot_projection_def by simp

text \<open>Small finite controls exercise malformed graph requests.  The valid
row has one Live self-loop and one Dead terminal child. Dead termination
is established separately by compositional termination receipts.\<close>

definition comma_future_certificate_fixture :: "nat comma_future_class_row list" where
  "comma_future_certificate_fixture =
    [\<lparr>comma_future_class_key = 0, comma_future_class_live = True,
      comma_future_class_slots = (Some 0, Some 1)\<rparr>,
     \<lparr>comma_future_class_key = 1, comma_future_class_live = False,
      comma_future_class_slots = (None, None)\<rparr>]"

lemmas comma_future_class_check_simps =
  comma_future_class_rows_shape_def
  comma_future_class_states_def comma_future_class_live_states_def
  comma_future_class_lookup_def comma_future_class_children_def
  comma_future_option_in_def comma_future_option_outside_def
  comma_future_class_live_slots_def
  comma_future_edge_def

lemma comma_future_certificate_fixture_checked:
  "comma_future_class_rows_shape comma_future_certificate_fixture"
  by (simp add: comma_future_class_check_simps comma_future_certificate_fixture_def)

lemma comma_future_certificate_duplicate_live_slot_rejected:
  "\<not> comma_future_class_rows_shape
    [\<lparr>comma_future_class_key = (0::nat), comma_future_class_live = True,
       comma_future_class_slots = (Some 0, Some 0)\<rparr>,
     \<lparr>comma_future_class_key = 1, comma_future_class_live = False,
       comma_future_class_slots = (None, None)\<rparr>]"
  by (simp add: comma_future_class_check_simps)

lemma comma_future_shape_alone_does_not_certify_dead_termination:
  "comma_future_class_rows_shape
    [\<lparr>comma_future_class_key = (0::nat), comma_future_class_live = True,
       comma_future_class_slots = (Some 0, Some 1)\<rparr>,
     \<lparr>comma_future_class_key = 1, comma_future_class_live = False,
       comma_future_class_slots = (Some 1, None)\<rparr>]"
  by (simp add: comma_future_class_check_simps)

lemma comma_future_certificate_foreign_child_rejected:
  "\<not> comma_future_class_rows_shape
    [\<lparr>comma_future_class_key = (0::nat), comma_future_class_live = True,
       comma_future_class_slots = (Some 0, Some 1)\<rparr>,
     \<lparr>comma_future_class_key = 1, comma_future_class_live = False,
       comma_future_class_slots = (Some 7, None)\<rparr>]"
  by (simp add: comma_future_class_check_simps)

lemma comma_future_certificate_changed_order_is_source_mismatch:
  "comma_future_class_rows_shape
      [\<lparr>comma_future_class_key = (0::nat), comma_future_class_live = True,
         comma_future_class_slots = (Some 1, Some 0)\<rparr>,
       \<lparr>comma_future_class_key = 1, comma_future_class_live = False,
         comma_future_class_slots = (None, None)\<rparr>] \<and>
    \<not> comma_future_ordered_slot_projection (id :: nat \<Rightarrow> nat) (Some 0, Some 1) (Some 1, Some 0)"
  by (simp add: comma_future_class_check_simps comma_future_ordered_slot_projection_def)

ML \<open>
  val checked = @{thms comma_future_class_rows_shape_graph_facts
    comma_future_changed_order_rejected_by_projection
    comma_future_certificate_fixture_checked
    comma_future_certificate_duplicate_live_slot_rejected
    comma_future_shape_alone_does_not_certify_dead_termination
    comma_future_certificate_foreign_child_rejected
    comma_future_certificate_changed_order_is_source_mismatch};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "oracle in finite future graph certificate";
  val _ = if Thm_Deps.has_skip_proof checked then
      error "skipped proof in finite future graph certificate" else ();
\<close>

end
