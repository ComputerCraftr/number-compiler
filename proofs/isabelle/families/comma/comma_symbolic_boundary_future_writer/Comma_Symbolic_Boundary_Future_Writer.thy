theory Comma_Symbolic_Boundary_Future_Writer
  imports Comma_Symbolic_Boundary_Writer_Unique.Comma_Symbolic_Writer_Terminal
    Comma_Symbolic_Future_Writer.Comma_Symbolic_Future_Writer
    Comma_Symbolic_Future_N2_Table_Binding.Comma_M204_N2_Table_Binding
begin

abbreviation comma_boundary_fixed_writer where
  "comma_boundary_fixed_writer k \<equiv> comma_symbolic_writer_then comma_source_round_writer
    (comma_symbolic_writer_dyadic k comma_source_round_writer)"
abbreviation comma_boundary_writer_state where
  "comma_boundary_writer_state state \<equiv> (snd state,comma_finite_initial (fst state),None)"
abbreviation comma_boundary_writer_physical where
  "comma_boundary_writer_physical state \<equiv> comma_boundary_value (fst state) (snd state)"
abbreviation comma_boundary_writer_endpoint where
  "comma_boundary_writer_endpoint k state \<equiv>
    comma_source_writer_value (comma_writer_advance (comma_boundary_fixed_writer k)
      (comma_boundary_writer_state state))"

lemma comma_boundary_writer_position_slots:
  assumes admitted: "comma_boundary_position_admitted state"
    and stop: "comma_symbolic_boundary_action k (fst state) = Comma_Guarded_Stop elapsed last_stop"
  shows "comma_child (comma_boundary_writer_endpoint k state) v \<longleftrightarrow>
    (\<exists>slot<2. \<exists>r. comma_future_edge (comma_boundary_position_slots k) state slot = Some r \<and>
      v = comma_boundary_writer_physical r)"
proof -
  have source: "comma_boundary_valid (fst state)" and exponent: "5 \<le> snd state"
    and phase: "snd (snd (fst state)) = snd state mod 924"
    using admitted by (simp_all add: comma_boundary_position_admitted_def)
  obtain final_p terminal delta where advance:
    "comma_writer_advance (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) =
      (final_p,terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a delta
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine delta))"
    and terminal_phase: "final_p+delta = snd state+elapsed"
    and unique: "comma_unique_literal_path (comma_writer_duration (comma_boundary_fixed_writer k)
      (comma_boundary_writer_state state)) (comma_boundary_writer_physical state) (comma_chart_value final_p terminal)"
    and cuts: "\<And>j. j \<le> comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) \<Longrightarrow>
      comma_literal_path j (comma_boundary_writer_physical state)
        (comma_writer_point (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) j) \<and>
      comma_literal_path (comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state state)-j)
        (comma_writer_point (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) j)
        (comma_chart_value final_p terminal)"
  proof (rule comma_boundary_writer_stop_unique[OF source exponent phase stop])
    fix final_p terminal delta
    assume advance': "comma_writer_advance (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) =
      (final_p,terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a delta
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine delta))"
      and terminal_phase': "final_p+delta = snd state+elapsed"
      and unique': "comma_unique_literal_path (comma_writer_duration (comma_boundary_fixed_writer k)
        (comma_boundary_writer_state state)) (comma_boundary_writer_physical state) (comma_chart_value final_p terminal)"
      and cuts': "\<And>j. j \<le> comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) \<Longrightarrow>
        comma_literal_path j (comma_boundary_writer_physical state)
          (comma_writer_point (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) j) \<and>
        comma_literal_path (comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state state)-j)
          (comma_writer_point (comma_boundary_fixed_writer k) (comma_boundary_writer_state state) j)
          (comma_chart_value final_p terminal)"
    show thesis by (rule that[OF advance' terminal_phase' unique' cuts'])
  qed
  note terminal = comma_boundary_writer_exact_terminal_children[OF source exponent advance]
  have phase_eq: "(snd (snd (fst state))+elapsed) mod 924 = (snd state+elapsed) mod 924"
    by (simp only: phase mod_add_left_eq)
  show ?thesis using terminal
    by (cases last_stop)
      (auto simp: advance comma_source_writer_value_def comma_boundary_position_slots_def
        comma_future_edge_def stop phase_eq terminal_phase comma_boundary_value_def
        comma_near_boundary_def comma_zero_boundary_def split: if_splits)
qed

theorem comma_m204_boundary_future_writer:
  assumes graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and checked: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action k q)"
  shows "comma_symbolic_future_writer {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots
    comma_boundary_position_admitted (comma_m204_boundary_class \<circ> fst) (comma_boundary_position_slots k)
    comma_boundary_writer_physical
    (\<lambda>s. comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state s))
    (comma_boundary_writer_endpoint k)
    (\<lambda>s. comma_writer_point (comma_boundary_fixed_writer k) (comma_boundary_writer_state s))"
proof -
  interpret source: comma_symbolic_future_source "{0..<4716}" "set comma_m204_graph_live"
    comma_m204_graph_slots comma_boundary_position_admitted "comma_m204_boundary_class \<circ> fst"
    "comma_boundary_position_slots k"
    by (rule comma_m204_physical_boundary_locale[OF graph checked])
  have admitted_writer: "comma_source_writer_admitted (comma_boundary_writer_state s)"
    if admitted: "comma_boundary_position_admitted s" for s
  proof -
    have valid: "comma_boundary_valid (fst s)" and exp: "5 \<le> snd s"
      using admitted by (simp_all add: comma_boundary_position_admitted_def)
    have chart: "comma_round_admitted (comma_finite_initial (fst s))"
      using valid by (cases "fst s"; auto simp: comma_boundary_valid_def comma_finite_initial_def)
    show ?thesis using chart exp by (simp add: comma_source_writer_admitted_def)
  qed
  have initial: "comma_source_writer_value (comma_boundary_writer_state s) = comma_boundary_writer_physical s"
    if admitted: "comma_boundary_position_admitted s" for s
    using comma_chart_initial_refines_boundary[of "fst s" "snd s"] admitted
    by (simp add: comma_source_writer_value_def comma_boundary_position_admitted_def)
  have sound: "comma_symbolic_writer_action_sound comma_source_writer_value comma_source_writer_admitted
      (comma_boundary_fixed_writer k)"
    by (rule comma_symbolic_writer_then_sound[OF comma_source_round_writer_sound
      comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound]])
  show ?thesis
  proof (rule comma_symbolic_future_writer.intro[OF source.comma_symbolic_future_source_axioms], unfold_locales)
    fix s assume admitted: "comma_boundary_position_admitted s"
    show "comma_unique_literal_path (comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state s))
        (comma_boundary_writer_physical s) (comma_boundary_writer_endpoint k s)"
      using comma_boundary_writer_unique_path[where k=k, OF admitted_writer[OF admitted]] initial[OF admitted] by simp
  next
    fix s v assume admitted: "comma_boundary_position_admitted s"
    have valid: "comma_boundary_valid (fst s)" using admitted by (simp add: comma_boundary_position_admitted_def)
    have result: "\<exists>n last_stop. comma_symbolic_boundary_action k (fst s) = Comma_Guarded_Stop n last_stop"
      using checked[OF valid] comma_m204_source_terminal_class_rejects_open
      by (cases "comma_symbolic_boundary_action k (fst s)") auto
    then obtain n last_stop where stop: "comma_symbolic_boundary_action k (fst s) = Comma_Guarded_Stop n last_stop" by blast
    show "comma_child (comma_boundary_writer_endpoint k s) v \<longleftrightarrow>
        (\<exists>slot<2. \<exists>r. comma_future_edge (comma_boundary_position_slots k) s slot = Some r \<and>
          v = comma_boundary_writer_physical r)"
      by (rule comma_boundary_writer_position_slots[OF admitted stop])
  next
    fix s i assume admitted: "comma_boundary_position_admitted s"
      and bound: "i \<le> comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state s)"
    show "comma_literal_path i (comma_boundary_writer_physical s)
        (comma_writer_point (comma_boundary_fixed_writer k) (comma_boundary_writer_state s) i)"
      using comma_symbolic_writer_checked_cut[OF sound admitted_writer[OF admitted] bound] initial[OF admitted] by simp
  qed
qed

theorem comma_source20_children_symbolic_liveness:
  assumes graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and checked: "\<And>q. comma_boundary_valid q \<Longrightarrow>
      comma_m204_source_terminal_class_check q (comma_symbolic_boundary_action k q)"
  shows "comma_literal_unbounded 19999999999" "\<not> comma_literal_unbounded 20000000000"
proof -
  interpret writer: comma_symbolic_future_writer "{0..<4716}" "set comma_m204_graph_live" comma_m204_graph_slots
    comma_boundary_position_admitted "comma_m204_boundary_class \<circ> fst" "comma_boundary_position_slots k"
    comma_boundary_writer_physical
    "\<lambda>s. comma_writer_duration (comma_boundary_fixed_writer k) (comma_boundary_writer_state s)"
    "comma_boundary_writer_endpoint k"
    "\<lambda>s. comma_writer_point (comma_boundary_fixed_writer k) (comma_boundary_writer_state s)"
    by (rule comma_m204_boundary_future_writer[OF graph checked])
  have north: "comma_boundary_position_admitted ((Comma_N,2,10),10)"
    and zero: "comma_boundary_position_admitted ((Comma_Z,2,10),10)"
    by (simp_all add: comma_boundary_position_admitted_def comma_boundary_valid_def)
  note live_n = writer.writer_physical_liveness[OF north]
  note live_z = writer.writer_physical_liveness[OF zero]
  show "comma_literal_unbounded 19999999999"
    using live_n comma_m204_source20_child_classes
    by (simp add: comma_m204_boundary_class_def comma_boundary_value_def)
  show "\<not> comma_literal_unbounded 20000000000"
    using live_z comma_m204_source20_child_classes
    by (simp add: comma_m204_boundary_class_def comma_boundary_value_def)
qed

ML \<open>
  val checked = @{thms comma_boundary_writer_position_slots comma_m204_boundary_future_writer
    comma_source20_children_symbolic_liveness};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Boundary Future writer" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary Future writer"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
