theory Comma_Symbolic_Boundary_Lift
  imports Comma_Symbolic_Boundary_Actions.Comma_Symbolic_Boundary_Actions
    Comma_Symbolic_Future_Ordered_Slots.Comma_Symbolic_Future_Ordered_Slots
begin

type_synonym comma_boundary_position = "comma_boundary_state \<times> nat"

definition comma_boundary_position_admitted :: "comma_boundary_position \<Rightarrow> bool" where
  "comma_boundary_position_admitted state \<longleftrightarrow>
    comma_boundary_valid (fst state) \<and> 5 \<le> snd state \<and>
      snd (snd (fst state)) = snd state mod 924"

definition comma_boundary_position_slots ::
    "nat \<Rightarrow> comma_boundary_position \<Rightarrow>
      comma_boundary_position option \<times> comma_boundary_position option" where
  "comma_boundary_position_slots k state =
    (let action = comma_symbolic_boundary_action k (fst state) in
      case action of Comma_Guarded_Stop n _ \<Rightarrow>
        map_prod (map_option (\<lambda>q. (q,snd state+n))) (map_option (\<lambda>q. (q,snd state+n)))
          (comma_symbolic_boundary_slots (fst state) action)
      | _ \<Rightarrow> (None,None))"

lemma comma_boundary_position_edge_lookup:
  "map_option fst (comma_future_edge (comma_boundary_position_slots k) state slot) =
    comma_future_edge (\<lambda>q. comma_symbolic_boundary_slots q (comma_symbolic_boundary_action k q))
      (fst state) slot"
proof -
  have option_identity: "map_option (\<lambda>x. x) candidate = candidate"
    for candidate :: "comma_boundary_state option"
    by (cases candidate) simp_all
  show ?thesis by (cases "comma_symbolic_boundary_action k (fst state)")
    (auto simp: comma_boundary_position_slots_def comma_future_edge_def
      option.map_comp comp_def option_identity split: if_splits)
qed

lemma comma_boundary_position_edge_exponent:
  assumes source: "comma_boundary_position_admitted state"
    and edge: "comma_future_edge (comma_boundary_position_slots k) state slot = Some child"
  shows "5 \<le> snd child"
    and "snd (snd (fst child)) = snd child mod 924"
proof -
  let ?action = "comma_symbolic_boundary_action k (fst state)"
  have projected: "comma_future_edge (\<lambda>q. comma_symbolic_boundary_slots q
      (comma_symbolic_boundary_action k q)) (fst state) slot = Some (fst child)"
    using comma_boundary_position_edge_lookup[of k state slot] edge by simp
  have only_fork: "\<exists>n a. action = Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
    if "comma_future_edge (\<lambda>r. comma_symbolic_boundary_slots r action) q slot = Some target"
    for action q target
    using that
  proof (cases action)
    case Comma_Guarded_Live
    then show ?thesis using that by (auto simp: comma_future_edge_def split: if_splits)
  next
    case (Comma_Guarded_Stop n terminal)
    then show ?thesis using that by (cases terminal) (auto simp: comma_future_edge_def split: if_splits)
  next
    case Comma_Guarded_Invalid
    then show ?thesis using that by (auto simp: comma_future_edge_def split: if_splits)
  qed
  have fixed: "comma_future_edge (\<lambda>r. comma_symbolic_boundary_slots r ?action)
      (fst state) slot = Some (fst child)"
    using projected by (simp only: comma_future_edge_def)
  obtain n a where fork: "?action = Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
    using only_fork[OF fixed] by blast
  let ?r = "snd (snd (fst state))"
  have cases: "child = ((Comma_N,a,(?r+n) mod 924),snd state+n) \<or>
    child = ((Comma_Z,a,(?r+n) mod 924),snd state+n)"
    using edge fork
    by (auto simp: comma_boundary_position_slots_def comma_future_edge_def split: if_splits)
  have shift: "(?r+n) mod 924 = (snd state+n) mod 924"
    using source by (simp add: comma_boundary_position_admitted_def mod_add_left_eq)
  show "5 \<le> snd child" using source cases by (auto simp: comma_boundary_position_admitted_def)
  show "snd (snd (fst child)) = snd child mod 924" using cases shift by auto
qed

text \<open>Physical traversal carries a decimal exponent. The graph class
still uses only the finite boundary coordinates. The exponent advances by
the checked first-stop displacement and remains congruent to the next phase.\<close>

theorem comma_m204_physical_boundary_locale:
  assumes graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and checked: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action k q)"
  shows "comma_symbolic_future_source {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots
    comma_boundary_position_admitted (comma_m204_boundary_class \<circ> fst) (comma_boundary_position_slots k)"
proof -
  let ?slots = "\<lambda>q. comma_symbolic_boundary_slots q (comma_symbolic_boundary_action k q)"
  interpret phase: comma_symbolic_future_source "{0..<4716}" "set comma_m204_graph_live"
    comma_m204_graph_slots comma_boundary_valid comma_m204_boundary_class ?slots
    by (rule comma_m204_checked_source_locale[OF graph checked])
  show ?thesis
  proof (rule comma_symbolic_future_source.intro[OF graph], unfold_locales)
    fix state
    assume "comma_boundary_position_admitted state"
    then have valid: "comma_boundary_valid (fst state)"
      by (simp add: comma_boundary_position_admitted_def)
    show "(comma_m204_boundary_class \<circ> fst) state \<in> {0..<4716}"
      using comma_m204_boundary_class_bounded[OF valid] by (simp only: comp_apply)
  next
    fix state slot child
    assume admitted: "comma_boundary_position_admitted state"
      and edge: "comma_future_edge (comma_boundary_position_slots k) state slot = Some child"
    have source: "comma_boundary_valid (fst state)"
      using admitted by (simp add: comma_boundary_position_admitted_def)
    have projected: "comma_future_edge ?slots (fst state) slot = Some (fst child)"
      using comma_boundary_position_edge_lookup[of k state slot] edge by simp
    have child: "comma_boundary_valid (fst child)" by (rule phase.source_child_admitted[OF source projected])
    show "comma_boundary_position_admitted child"
      using child comma_boundary_position_edge_exponent[OF admitted edge]
      by (simp add: comma_boundary_position_admitted_def)
  next
    fix state :: comma_boundary_position and slot :: nat
    assume admitted: "comma_boundary_position_admitted state" and slot: "slot < 2"
    have source: "comma_boundary_valid (fst state)"
      using admitted by (simp add: comma_boundary_position_admitted_def)
    have projected: "map_option comma_m204_boundary_class (comma_future_edge ?slots (fst state) slot) =
      comma_future_edge comma_m204_graph_slots (comma_m204_boundary_class (fst state)) slot"
      by (rule phase.source_slots_exact[OF source slot])
    have compose: "map_option (comma_m204_boundary_class \<circ> fst)
          (comma_future_edge (comma_boundary_position_slots k) state slot) =
        map_option comma_m204_boundary_class
          (map_option fst (comma_future_edge (comma_boundary_position_slots k) state slot))"
      by (simp add: option.map_comp)
    show "map_option (comma_m204_boundary_class \<circ> fst)
          (comma_future_edge (comma_boundary_position_slots k) state slot) =
        comma_future_edge comma_m204_graph_slots ((comma_m204_boundary_class \<circ> fst) state) slot"
      using compose comma_boundary_position_edge_lookup[of k state slot] projected by (simp only: comp_apply)
  qed
qed

ML \<open>
  val checked = @{thms comma_boundary_position_edge_lookup comma_boundary_position_edge_exponent
    comma_m204_physical_boundary_locale};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Physical boundary exponent lift" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact physical boundary classes"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
