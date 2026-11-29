theory Comma_Symbolic_Boundary_Writer_Unique
  imports Comma_Symbolic_Boundary_Writer_Binding.Comma_Symbolic_Boundary_Writer_Binding
    Comma_Symbolic_Round_Unique.Comma_Symbolic_Round_Unique
    Comma_Symbolic_Boundary_Lift.Comma_Symbolic_Boundary_Lift
begin

text \<open>The boundary writer's fixed duration, endpoint, and every cut refer
 to the same advance operation whose status is authenticated by the typed stop.\<close>

lemma comma_boundary_writer_unique_path:
  fixes k :: nat
  assumes admitted: "comma_source_writer_admitted state"
  defines "writer \<equiv> comma_symbolic_writer_then comma_source_round_writer
    (comma_symbolic_writer_dyadic k comma_source_round_writer)"
  shows "comma_unique_literal_path (comma_writer_duration writer state)
    (comma_source_writer_value state)
    (comma_source_writer_value (comma_writer_advance writer state))"
proof -
  let ?first = "comma_writer_advance comma_source_round_writer state"
  let ?later = "comma_symbolic_writer_dyadic k comma_source_round_writer"
  have middle: "comma_source_writer_admitted ?first"
    using comma_source_round_writer_sound admitted
    by (auto simp only: comma_symbolic_writer_action_sound_def)
  note head = comma_source_writer_atom_unique[OF admitted]
  note tail = comma_source_writer_dyadic_unique[OF middle]
  show ?thesis using comma_unique_literal_path_append[OF head tail]
    by (simp only: writer_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs)
qed

theorem comma_boundary_writer_stop_unique:
  fixes q :: comma_boundary_state and k :: nat
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "snd (snd q) = p mod 924"
    and stop: "comma_symbolic_boundary_action k q = Comma_Guarded_Stop elapsed last_stop"
  defines "writer \<equiv> comma_symbolic_writer_then comma_source_round_writer
    (comma_symbolic_writer_dyadic k comma_source_round_writer)"
  obtains final_p terminal delta where
    "comma_writer_advance writer (p,comma_finite_initial q,None) =
      (final_p,terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a delta
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine delta))"
    "final_p+delta = p+elapsed"
    "comma_unique_literal_path (comma_writer_duration writer (p,comma_finite_initial q,None))
      (comma_boundary_value q p) (comma_chart_value final_p terminal)"
    "\<And>j. j \<le> comma_writer_duration writer (p,comma_finite_initial q,None) \<Longrightarrow>
      comma_literal_path j (comma_boundary_value q p)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) \<and>
      comma_literal_path (comma_writer_duration writer (p,comma_finite_initial q,None)-j)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) (comma_chart_value final_p terminal)"
proof -
  have round_admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  have admitted: "comma_source_writer_admitted (p,comma_finite_initial q,None)"
    using round_admitted exponent by (simp add: comma_source_writer_admitted_def)
  obtain final_p terminal delta where advance:
    "comma_writer_advance writer (p,comma_finite_initial q,None) =
      (final_p,terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a delta
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine delta))"
    and terminal_phase: "final_p+delta = p+elapsed"
    and cuts: "\<And>j. j \<le> comma_writer_duration writer (p,comma_finite_initial q,None) \<Longrightarrow>
      comma_literal_path j (comma_boundary_value q p)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) \<and>
      comma_literal_path (comma_writer_duration writer (p,comma_finite_initial q,None)-j)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) (comma_chart_value final_p terminal)"
  proof (rule comma_boundary_writer_stop_exact[OF source exponent phase stop, folded writer_def])
    fix final_p terminal delta
    assume advance': "comma_writer_advance writer (p,comma_finite_initial q,None) =
      (final_p,terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a delta
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine delta))"
      and terminal_phase': "final_p+delta = p+elapsed"
      and cuts': "\<And>j. j \<le> comma_writer_duration writer (p,comma_finite_initial q,None) \<Longrightarrow>
        comma_literal_path j (comma_boundary_value q p)
          (comma_writer_point writer (p,comma_finite_initial q,None) j) \<and>
        comma_literal_path (comma_writer_duration writer (p,comma_finite_initial q,None)-j)
          (comma_writer_point writer (p,comma_finite_initial q,None) j) (comma_chart_value final_p terminal)"
    show thesis by (rule that[OF advance' terminal_phase' cuts'])
  qed
  have initial: "comma_chart_value p (comma_finite_initial q) = comma_boundary_value q p"
    by (rule comma_chart_initial_refines_boundary[OF source])
  have unique: "comma_unique_literal_path (comma_writer_duration writer (p,comma_finite_initial q,None))
      (comma_boundary_value q p) (comma_chart_value final_p terminal)"
    using comma_boundary_writer_unique_path[where k=k, OF admitted, folded writer_def]
    by (simp only: comma_source_writer_value_def prod.case advance initial)
  show thesis by (rule that[OF advance terminal_phase unique cuts])
qed

ML \<open>
  val checked = @{thms comma_boundary_writer_unique_path comma_boundary_writer_stop_unique};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Boundary writer unique stop and cuts" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Boundary writer unique stop and cuts" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
