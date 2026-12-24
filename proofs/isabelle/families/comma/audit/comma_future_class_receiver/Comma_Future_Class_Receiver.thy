theory Comma_Future_Class_Receiver
  imports Comma_Future_Class_Transport.Comma_Future_Class_Transport
    Comma_CRT_Projected_Boundary.Comma_CRT_Projected_Boundary
    Comma_CRT_Ordered_Future_Ports.Comma_CRT_Ordered_Future_Ports
begin

text \<open>A class row carries the complete output label separately from the
finite graph row.  Its key is only a reference into the checked graph; the
label and ordered N/Z slots are authenticated by source readers below.\<close>

type_synonym 'a comma_future_labeled_class_row =
  "'a comma_future_class_row \<times> (nat \<times> comma_decade_terminal)"

definition comma_future_labeled_graph_rows ::
    "'a comma_future_labeled_class_row list \<Rightarrow> 'a comma_future_class_row list" where
  "comma_future_labeled_graph_rows rows = map fst rows"

definition comma_future_labeled_output_lookup ::
    "'a comma_future_labeled_class_row list \<Rightarrow> 'a \<Rightarrow>
      (nat \<times> comma_decade_terminal) option" where
  "comma_future_labeled_output_lookup rows cid =
    map_of (map (\<lambda>(row,label). (comma_future_class_key row,label)) rows) cid"

text \<open>The dense proposal array stores only the complete output label and
the live bit with its ordered N/Z slots. The requested index supplies the
graph key at the read boundary; the production reader therefore needs only
the checked index and one payload lookup.\<close>

type_synonym comma_future_indexed_action_payload =
  "(nat \<times> comma_decade_terminal) \<times> (bool \<times> (nat option \<times> nat option))"

definition comma_future_indexed_action_row ::
    "nat \<Rightarrow> comma_future_indexed_action_payload \<Rightarrow>
      nat comma_future_labeled_class_row" where
  "comma_future_indexed_action_row cid payload =
    (\<lparr>comma_future_class_key = cid,
      comma_future_class_live = fst (snd payload),
      comma_future_class_slots = snd (snd payload)\<rparr>, fst payload)"

definition comma_future_indexed_action_lookup ::
    "comma_future_indexed_action_payload list \<Rightarrow> nat \<Rightarrow>
      nat comma_future_labeled_class_row option" where
  "comma_future_indexed_action_lookup payloads cid =
    (if cid < length payloads then
      Some (comma_future_indexed_action_row cid (payloads ! cid))
    else None)"

definition comma_future_indexed_action_rows ::
    "comma_future_indexed_action_payload list \<Rightarrow>
      nat comma_future_labeled_class_row list" where
  "comma_future_indexed_action_rows payloads =
    map (\<lambda>cid. comma_future_indexed_action_row cid (payloads ! cid))
      [0..<length payloads]"

lemma comma_future_indexed_action_lookup_in_range:
  assumes bound: "cid < length payloads"
  shows "comma_future_indexed_action_lookup payloads cid =
    Some (comma_future_indexed_action_row cid (payloads ! cid))"
  using bound by (simp add: comma_future_indexed_action_lookup_def)

lemma comma_future_indexed_action_lookup_out_of_range:
  assumes bound: "length payloads \<le> cid"
  shows "comma_future_indexed_action_lookup payloads cid = None"
  using bound by (simp add: comma_future_indexed_action_lookup_def)

lemma comma_future_indexed_action_lookup_binding:
  assumes lookup: "comma_future_indexed_action_lookup payloads cid = Some (class_row,label)"
  shows "cid < length payloads \<and>
    comma_future_class_key class_row = cid \<and>
    (label, (comma_future_class_live class_row,
      comma_future_class_slots class_row)) = payloads ! cid"
  using lookup by (auto simp: comma_future_indexed_action_lookup_def
    comma_future_indexed_action_row_def split: if_splits)

lemma comma_crt_indexed_map_of:
  "map_of (map (\<lambda>i. (i,value i)) xs) q =
    (if q \<in> set xs then Some (value q) else None)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons i xs)
  then show ?case by (cases "i=q") auto
qed

lemma comma_crt_indexed_class_lookup:
  assumes key: "\<And>i. i < bound \<Longrightarrow>
      comma_future_class_key (row_at i) = i"
  shows "comma_future_class_lookup (map row_at [0..<bound]) q =
    (if q < bound then Some (comma_future_class_live (row_at q),
      comma_future_class_slots (row_at q)) else None)"
proof -
  have pairs:
    "map (\<lambda>row. (comma_future_class_key row,
        (comma_future_class_live row, comma_future_class_slots row)))
      (map row_at [0..<bound]) =
     map (\<lambda>i. (i, (comma_future_class_live (row_at i),
        comma_future_class_slots (row_at i)))) [0..<bound]"
  proof -
    have "map (\<lambda>row. (comma_future_class_key row,
        (comma_future_class_live row, comma_future_class_slots row)))
        (map row_at [0..<bound]) =
      map (\<lambda>i. (comma_future_class_key (row_at i),
        (comma_future_class_live (row_at i), comma_future_class_slots (row_at i))))
        [0..<bound]"
      by (simp only: map_map comp_def)
    also have "... = map (\<lambda>i. (i,
        (comma_future_class_live (row_at i), comma_future_class_slots (row_at i))))
        [0..<bound]"
    proof (rule map_cong[OF refl])
      fix i assume "i \<in> set [0..<bound]"
      then show "(comma_future_class_key (row_at i),
          (comma_future_class_live (row_at i), comma_future_class_slots (row_at i))) =
        (i, (comma_future_class_live (row_at i), comma_future_class_slots (row_at i)))"
        using key by auto
    qed
    finally show ?thesis .
  qed
  show ?thesis
    unfolding comma_future_class_lookup_def pairs
    by (simp add: comma_crt_indexed_map_of)
qed

lemma comma_crt_indexed_labeled_output_lookup:
  "comma_future_labeled_output_lookup (comma_future_indexed_action_rows payloads) cid =
    (if cid < length payloads then Some (fst (payloads ! cid)) else None)"
proof -
  have pairs:
    "map (\<lambda>(row,label). (comma_future_class_key row,label))
      (comma_future_indexed_action_rows payloads) =
     map (\<lambda>i. (i, fst (payloads ! i))) [0..<length payloads]"
    by (simp add: comma_future_indexed_action_rows_def
      comma_future_indexed_action_row_def)
  show ?thesis
    unfolding comma_future_labeled_output_lookup_def pairs
    by (simp add: comma_crt_indexed_map_of)
qed

lemma comma_crt_indexed_action_class_lookup:
  "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid =
    (if cid < length payloads then
      Some (fst (snd (payloads ! cid)), snd (snd (payloads ! cid))) else None)"
proof -
  let ?row_at = "\<lambda>i. fst (comma_future_indexed_action_row i (payloads ! i))"
  have key: "\<And>i. i < length payloads \<Longrightarrow>
      comma_future_class_key (?row_at i) = i"
    by (simp add: comma_future_indexed_action_row_def)
  have lookup:
    "comma_future_class_lookup (map ?row_at [0..<length payloads]) cid =
      (if cid < length payloads then
        Some (comma_future_class_live (?row_at cid),
          comma_future_class_slots (?row_at cid)) else None)"
    by (rule comma_crt_indexed_class_lookup[OF key])
  have graph_rows:
    "comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads) =
      map ?row_at [0..<length payloads]"
  proof -
    have fused:
      "map fst (map (\<lambda>i. comma_future_indexed_action_row i (payloads ! i))
          [0..<length payloads]) =
        map (fst \<circ> (\<lambda>i. comma_future_indexed_action_row i (payloads ! i)))
          [0..<length payloads]"
      by (rule map_map)
    also have "... = map ?row_at [0..<length payloads]"
    proof (rule map_cong[OF refl])
      fix i assume "i \<in> set [0..<length payloads]"
      show "(fst \<circ> (\<lambda>i. comma_future_indexed_action_row i (payloads ! i))) i =
          ?row_at i"
        by (simp only: comp_def)
    qed
    finally show ?thesis
      by (simp only: comma_future_labeled_graph_rows_def
        comma_future_indexed_action_rows_def)
  qed
  show ?thesis
    using lookup graph_rows
    by (simp add: comma_future_indexed_action_row_def)
qed

lemma comma_future_indexed_action_lookup_receivers:
  assumes lookup:
    "comma_future_indexed_action_lookup payloads cid = Some (class_row,label)"
  shows "comma_future_labeled_output_lookup
      (comma_future_indexed_action_rows payloads) cid = Some label"
    and "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid =
      Some (comma_future_class_live class_row, comma_future_class_slots class_row)"
proof -
  have binding: "cid < length payloads \<and>
      comma_future_class_key class_row = cid \<and>
      (label, (comma_future_class_live class_row,
        comma_future_class_slots class_row)) = payloads ! cid"
    by (rule comma_future_indexed_action_lookup_binding[OF lookup])
  have bound: "cid < length payloads" using binding by blast
  have payload: "(label, (comma_future_class_live class_row,
      comma_future_class_slots class_row)) = payloads ! cid"
    using binding by blast
  have payload_at: "payloads ! cid =
      (label, (comma_future_class_live class_row,
        comma_future_class_slots class_row))"
    using payload by (rule sym)
  show "comma_future_labeled_output_lookup
      (comma_future_indexed_action_rows payloads) cid = Some label"
    using comma_crt_indexed_labeled_output_lookup[of payloads cid] bound payload_at
    by simp
  show "comma_future_class_lookup
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid =
      Some (comma_future_class_live class_row, comma_future_class_slots class_row)"
    using comma_crt_indexed_action_class_lookup[of payloads cid] bound payload_at
    by simp
qed

definition comma_future_reader_class_at ::
    "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> 'a option) \<Rightarrow>
      comma_boundary_state \<Rightarrow> 'a option" where
  "comma_future_reader_class_at reader q = (case q of (kind,digit,phase) \<Rightarrow>
    reader kind digit (comma_summary_clock_of phase))"

definition comma_future_reader_output_at ::
    "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
      (nat \<times> comma_decade_terminal) option) \<Rightarrow>
      comma_boundary_state \<Rightarrow> (nat \<times> comma_decade_terminal) option" where
  "comma_future_reader_output_at reader q = (case q of (kind,digit,phase) \<Rightarrow>
    reader kind digit (comma_summary_clock_of phase))"

definition comma_future_reader_class_of ::
    "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> 'a option) \<Rightarrow>
      comma_boundary_state \<Rightarrow> 'a" where
  "comma_future_reader_class_of reader q = the (comma_future_reader_class_at reader q)"

lemma comma_future_labeled_output_in_graph:
  assumes lookup: "comma_future_labeled_output_lookup rows cid = Some label"
  shows "cid \<in> comma_future_class_states (comma_future_labeled_graph_rows rows)"
proof -
  have "(cid,label) \<in> set (map (\<lambda>(row,out). (comma_future_class_key row,out)) rows)"
    using lookup unfolding comma_future_labeled_output_lookup_def by (rule map_of_SomeD)
  then obtain entry where entry: "entry \<in> set rows" and
    binding: "(cid,label) = (case entry of (row,out) \<Rightarrow> (comma_future_class_key row,out))"
    by (simp only: set_map; elim imageE)
  have key: "cid = comma_future_class_key (fst entry)"
    using binding by (cases entry) simp
  show ?thesis
    unfolding comma_future_class_states_def comma_future_labeled_graph_rows_def set_map image_image
    unfolding key comp_def by (rule imageI[OF entry])
qed

text \<open>The head receipt binds one projected summary output to the selected
class's full label. A fork keeps separate ordered N and Z slots even when
both readers return the same class key. The physical exponent advance is
represented by a shifted CRT clock, not by a class identifier.\<close>

definition comma_future_head_row_binding ::
    "'a comma_future_labeled_class_row list \<Rightarrow>
      (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> 'a option) \<Rightarrow>
      (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
        (nat \<times> comma_decade_terminal) option) \<Rightarrow>
      comma_boundary_state \<Rightarrow> bool" where
  "comma_future_head_row_binding rows class_reader output_reader q \<longleftrightarrow>
    (case q of (kind,digit,phase) \<Rightarrow>
      (\<exists>height terminal cid.
        class_reader kind digit (comma_summary_clock_of phase) = Some cid \<and>
        output_reader kind digit (comma_summary_clock_of phase) = Some (height,terminal) \<and>
        comma_future_labeled_output_lookup rows cid = Some (height,terminal) \<and>
        (case comma_summary_outcome height terminal of
          Comma_Landmine_At _ \<Rightarrow>
            comma_future_class_children (comma_future_labeled_graph_rows rows) cid = (None,None)
        | Comma_Fork_At a delta \<Rightarrow>
            (\<exists>north zero.
              class_reader Comma_N a (comma_crt_shifted_clock (int delta)
                (comma_summary_clock_of phase)) = Some north \<and>
              class_reader Comma_Z a (comma_crt_shifted_clock (int delta)
                (comma_summary_clock_of phase)) = Some zero \<and>
              comma_future_class_children (comma_future_labeled_graph_rows rows) cid =
                (Some north,Some zero)))))"

definition comma_crt_projected_head_readout ::
    "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> nat \<times> comma_decade_terminal) \<Rightarrow>
      (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
        comma_summary_control option) \<Rightarrow>
      (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
        (nat \<times> comma_decade_terminal) option) \<Rightarrow>
      comma_boundary_state \<Rightarrow> bool" where
  "comma_crt_projected_head_readout summary control_reader output_reader q \<longleftrightarrow>
    (case q of (kind,digit,phase) \<Rightarrow>
      (\<exists>control.
        control_reader kind digit (comma_summary_clock_of phase) = Some control \<and>
        comma_crt_chart_projection phase
          (comma_summary_chart_control phase (comma_finite_initial q)) = control \<and>
        output_reader kind digit (comma_summary_clock_of phase) =
          comma_crt_boundary_summary summary (comma_summary_clock_of phase) control))"

lemma comma_crt_projected_head_class_action:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and projection: "comma_crt_projected_head_readout summary control_reader output_reader q"
    and binding: "comma_future_head_row_binding rows class_reader output_reader q"
  shows "comma_semantic_macro_defined q"
    and "comma_future_reader_class_of class_reader q \<in>
      comma_future_class_states (comma_future_labeled_graph_rows rows)"
    and "comma_future_labeled_output_lookup rows
      (comma_future_reader_class_of class_reader q) =
        comma_future_reader_output_at output_reader q"
    and "map (comma_future_reader_class_of class_reader)
        (comma_semantic_total_children q) =
      comma_future_ordered_children
        (comma_future_class_children (comma_future_labeled_graph_rows rows))
        (comma_future_reader_class_of class_reader q)"
proof -
  obtain kind digit phase where q: "q=(kind,digit,phase)"
    by (cases q) auto
  obtain control where control_read:
      "control_reader kind digit (comma_summary_clock_of phase) = Some control"
    and projected:
      "comma_crt_chart_projection phase
        (comma_summary_chart_control phase (comma_finite_initial q)) = control"
    and output_exact:
      "output_reader kind digit (comma_summary_clock_of phase) =
        comma_crt_boundary_summary summary (comma_summary_clock_of phase) control"
    using projection by (auto simp: comma_crt_projected_head_readout_def q)
  obtain height terminal cid where class_read:
      "class_reader kind digit (comma_summary_clock_of phase) = Some cid"
    and output_read:
      "output_reader kind digit (comma_summary_clock_of phase) = Some (height,terminal)"
    and label:
      "comma_future_labeled_output_lookup rows cid = Some (height,terminal)"
    and slots:
      "case comma_summary_outcome height terminal of
        Comma_Landmine_At _ \<Rightarrow>
          comma_future_class_children (comma_future_labeled_graph_rows rows) cid = (None,None)
      | Comma_Fork_At a delta \<Rightarrow>
          (\<exists>north zero.
            class_reader Comma_N a (comma_crt_shifted_clock (int delta)
              (comma_summary_clock_of phase)) = Some north \<and>
            class_reader Comma_Z a (comma_crt_shifted_clock (int delta)
              (comma_summary_clock_of phase)) = Some zero \<and>
            comma_future_class_children (comma_future_labeled_graph_rows rows) cid =
              (Some north,Some zero))"
    using binding by (auto simp: comma_future_head_row_binding_def q)
  have readout:
    "comma_crt_boundary_summary summary (comma_summary_clock_of phase) control =
      Some (height,terminal)"
    using output_exact output_read by simp
  have physical_phase: "snd (snd q) = phase" unfolding q by simp
  have source_bound: "comma_crt_chart_projection (snd (snd q))
      (comma_summary_chart_control (snd (snd q)) (comma_finite_initial q)) = control"
    using projected by (simp only: physical_phase)
  have read_bound: "comma_crt_boundary_summary summary (comma_summary_clock_of (snd (snd q))) control =
      Some (height,terminal)"
    using readout by (simp only: physical_phase)
  have action_defined: "comma_semantic_macro_defined q"
    by (rule comma_crt_projected_boundary_action(1)[OF valid checked source_bound read_bound])
  have action_macro:
    "comma_semantic_total_macro q = comma_summary_outcome height terminal"
    by (rule comma_crt_projected_boundary_action(2)[OF valid checked source_bound read_bound])
  show "comma_semantic_macro_defined q" by (rule action_defined)
  have selected: "comma_future_reader_class_of class_reader q = cid"
    by (simp add: comma_future_reader_class_of_def comma_future_reader_class_at_def q class_read)
  show "comma_future_reader_class_of class_reader q \<in>
      comma_future_class_states (comma_future_labeled_graph_rows rows)"
    unfolding selected by (rule comma_future_labeled_output_in_graph[OF label])
  show "comma_future_labeled_output_lookup rows
      (comma_future_reader_class_of class_reader q) =
        comma_future_reader_output_at output_reader q"
    unfolding selected by (simp add: comma_future_reader_output_at_def q output_read label)
  have physical_reads:
    "map (\<lambda>(kind,digit,phase). class_reader kind digit (comma_summary_clock_of phase))
        (comma_semantic_total_children q) =
      (case comma_summary_outcome height terminal of
        Comma_Landmine_At _ \<Rightarrow> []
      | Comma_Fork_At a delta \<Rightarrow>
          [class_reader Comma_N a (comma_crt_shifted_clock (int delta)
              (comma_summary_clock_of phase)),
           class_reader Comma_Z a (comma_crt_shifted_clock (int delta)
              (comma_summary_clock_of phase))])"
    using comma_boundary_children_crt_order[OF action_macro, where read=class_reader]
    by (simp only: physical_phase Let_def)
  show "map (comma_future_reader_class_of class_reader)
        (comma_semantic_total_children q) =
      comma_future_ordered_children
        (comma_future_class_children (comma_future_labeled_graph_rows rows))
        (comma_future_reader_class_of class_reader q)"
    using physical_reads slots class_read selected
    by (cases "comma_summary_outcome height terminal")
      (auto simp: comma_future_reader_class_of_def comma_future_reader_class_at_def
        comma_future_reader_output_at_def comma_future_ordered_children_def
        comma_future_labeled_graph_rows_def comma_future_edge_def
        comma_crt_physical_clock_shift q split: option.splits)
qed

text \<open>A physical selector must still justify the indexed payload and
both receiving slots.  The index lookup contributes no independent source
authority; in particular a dead row is not inferred from a missing key.\<close>

lemma comma_crt_indexed_source_head_binding:
  fixes payloads :: "comma_future_indexed_action_payload list"
  assumes parent: "class_reader kind digit (comma_summary_clock_of phase) = Some cid"
    and bound: "cid < length payloads"
    and payload: "payloads ! cid = ((height,terminal),(live,slots))"
    and output_read: "output_reader kind digit (comma_summary_clock_of phase) = Some (height,terminal)"
    and ports: "case comma_summary_outcome height terminal of
      Comma_Landmine_At _ \<Rightarrow> slots = (None,None)
    | Comma_Fork_At a delta \<Rightarrow> (\<exists>north zero.
        class_reader Comma_N a (comma_crt_shifted_clock (int delta)
          (comma_summary_clock_of phase)) = Some north \<and>
        class_reader Comma_Z a (comma_crt_shifted_clock (int delta)
          (comma_summary_clock_of phase)) = Some zero \<and>
        slots = (Some north,Some zero))"
  shows "comma_future_head_row_binding (comma_future_indexed_action_rows payloads)
    class_reader output_reader (kind,digit,phase)"
proof -
  have label: "comma_future_labeled_output_lookup
      (comma_future_indexed_action_rows payloads) cid = Some (height,terminal)"
    using bound payload by (simp add: comma_crt_indexed_labeled_output_lookup)
  have children: "comma_future_class_children
      (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)) cid = slots"
    using bound payload by (simp add: comma_future_class_children_def
      comma_crt_indexed_action_class_lookup)
  show ?thesis using parent output_read label children ports
    by (auto simp: comma_future_head_row_binding_def split: comma_finite_outcome.splits)
qed

lemma comma_crt_indexed_source_ordered_action:
  fixes payloads :: "comma_future_indexed_action_payload list"
  assumes valid: "comma_boundary_valid (kind,digit,phase)"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and projection: "comma_crt_projected_head_readout summary control_reader output_reader (kind,digit,phase)"
    and parent: "class_reader kind digit (comma_summary_clock_of phase) = Some cid"
    and bound: "cid < length payloads"
    and payload: "payloads ! cid = ((height,terminal),(live,slots))"
    and output_read: "output_reader kind digit (comma_summary_clock_of phase) = Some (height,terminal)"
    and ports: "case comma_summary_outcome height terminal of
      Comma_Landmine_At _ \<Rightarrow> slots = (None,None)
    | Comma_Fork_At a delta \<Rightarrow> (\<exists>north zero.
        class_reader Comma_N a (comma_crt_shifted_clock (int delta)
          (comma_summary_clock_of phase)) = Some north \<and>
        class_reader Comma_Z a (comma_crt_shifted_clock (int delta)
          (comma_summary_clock_of phase)) = Some zero \<and>
        slots = (Some north,Some zero))"
  shows "comma_semantic_macro_defined (kind,digit,phase)"
    and "comma_future_reader_class_of class_reader (kind,digit,phase) \<in>
      comma_future_class_states (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads))"
    and "comma_future_labeled_output_lookup (comma_future_indexed_action_rows payloads)
      (comma_future_reader_class_of class_reader (kind,digit,phase)) = comma_future_reader_output_at output_reader (kind,digit,phase)"
    and "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children (kind,digit,phase)) =
      comma_future_ordered_children
        (comma_future_class_children (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)))
        (comma_future_reader_class_of class_reader (kind,digit,phase))"
proof -
  have binding: "comma_future_head_row_binding (comma_future_indexed_action_rows payloads)
      class_reader output_reader (kind,digit,phase)"
    by (rule comma_crt_indexed_source_head_binding[OF parent bound payload output_read ports])
  show "comma_semantic_macro_defined (kind,digit,phase)"
    and "comma_future_reader_class_of class_reader (kind,digit,phase) \<in>
      comma_future_class_states (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads))"
    and "comma_future_labeled_output_lookup (comma_future_indexed_action_rows payloads)
      (comma_future_reader_class_of class_reader (kind,digit,phase)) = comma_future_reader_output_at output_reader (kind,digit,phase)"
    and "map (comma_future_reader_class_of class_reader) (comma_semantic_total_children (kind,digit,phase)) =
      comma_future_ordered_children
        (comma_future_class_children (comma_future_labeled_graph_rows (comma_future_indexed_action_rows payloads)))
        (comma_future_reader_class_of class_reader (kind,digit,phase))"
    using comma_crt_projected_head_class_action[OF valid checked projection binding] by blast+
qed

ML \<open>
  val checked = @{thms comma_crt_indexed_map_of comma_crt_indexed_class_lookup
    comma_crt_indexed_labeled_output_lookup comma_crt_indexed_action_class_lookup
    comma_future_indexed_action_lookup_binding comma_future_indexed_action_lookup_receivers
    comma_future_labeled_output_in_graph comma_crt_projected_head_class_action
    comma_crt_indexed_source_head_binding comma_crt_indexed_source_ordered_action};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "projected full-label ordered Future receiver" (Comma_Proof_Dependency_Audit.fuel_forest_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Projected full-label Future receiver depends on an oracle or skip";
\<close>

end
