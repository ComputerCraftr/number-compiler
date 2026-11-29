theory Comma_Symbolic_Source_Terminal_Class
  imports Comma_Symbolic_Source_Fork_Class.Comma_Symbolic_Source_Fork_Class
begin

text \<open>Extend the typed fork check to the other first-terminal outcome.
A landmine must have an empty candidate row. Live and Invalid cannot pass.
This check does not by itself connect the supplied action to source q.\<close>

definition comma_m204_source_terminal_class_check ::
    "comma_boundary_state \<Rightarrow> comma_guarded_decade \<Rightarrow> bool" where
  "comma_m204_source_terminal_class_check q action \<longleftrightarrow>
    (comma_m204_source_fork_class_check q action \<or>
      (comma_boundary_valid q \<and>
        (case action of Comma_Guarded_Stop elapsed Comma_Terminal_Landmine \<Rightarrow>
          (case comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q of
            Some source_class \<Rightarrow> comma_m204_graph_children source_class = []
          | None \<Rightarrow> False)
        | _ \<Rightarrow> False)))"

theorem comma_m204_source_terminal_class_check_exact:
  assumes checked: "comma_m204_source_terminal_class_check q action"
  shows "comma_m204_source_fork_class_check q action \<or>
    (\<exists>elapsed source_class. comma_boundary_valid q \<and>
      action = Comma_Guarded_Stop elapsed Comma_Terminal_Landmine \<and>
      comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots q = Some source_class \<and>
      comma_m204_graph_children source_class = [])"
  using checked
  by (auto simp: comma_m204_source_terminal_class_check_def
    split: comma_guarded_decade.splits comma_decade_terminal.splits option.splits)

lemma comma_m204_source_terminal_class_rejects_open:
  "\<not> comma_m204_source_terminal_class_check q (Comma_Guarded_Live c)"
  "\<not> comma_m204_source_terminal_class_check q Comma_Guarded_Invalid"
  by (simp_all add: comma_m204_source_terminal_class_check_def comma_m204_source_fork_class_check_def)

lemma comma_guard_round_landmine_exact:
  assumes "comma_guard_round_result outcome = Comma_Guarded_Stop 0 Comma_Terminal_Landmine"
  shows "outcome = Comma_Round_Landmine 0"
proof (cases outcome)
  case (Comma_Round_Cross position)
  then show ?thesis using assms
    by (cases position) (auto simp: comma_guard_round_result_def split: if_splits)
qed (use assms in \<open>auto simp: comma_guard_round_result_def split: if_splits\<close>)

theorem comma_symbolic_round_landmine_physical:
  assumes exponent: "5 \<le> p" and source: "comma_round_admitted source"
    and receipt: "comma_symbolic_round_receipt p source = (elapsed,terminal,Comma_Round_Landmine delta)"
  shows "comma_literal_path elapsed (comma_chart_value p source) (comma_chart_value p terminal)"
    and "\<nexists>target. comma_child (comma_chart_value p terminal) target"
proof -
  have admitted: "comma_round_admitted terminal"
    and landmine: "comma_finite_step (p mod 924) terminal = Comma_Landmine delta"
    using comma_symbolic_round_terminal_chart[OF source, of p] receipt by simp_all
  obtain f delta' h where terminal: "terminal = Comma_Near f delta' h"
    using landmine by (cases terminal) (auto simp: comma_entry_control_formula split: if_splits)
  have extent: "delta' = delta"
    using landmine terminal by (auto simp: comma_near_control_formula Let_def split: if_splits)
  have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
    using admitted terminal by simp_all
  have sector: "comma_sector f (p+delta) (comma_chart_value p terminal)"
    using comma_near_chart_checked_sector[OF bounds(1,2) exponent bounds(3,4), of delta]
      terminal extent by simp
  have exponent2: "2 \<le> p+delta" using exponent by simp
  have chart: "comma_chart_value p terminal = comma_chart_value p (Comma_Near f delta h)"
    using terminal extent by simp
  have step: "comma_finite_step (p mod 924) (Comma_Near f delta h) = Comma_Landmine delta"
    using landmine terminal extent by simp
  show "comma_literal_path elapsed (comma_chart_value p source) (comma_chart_value p terminal)"
    using comma_symbolic_round_receipt_physical[OF exponent source] receipt by simp
  show "\<nexists>target. comma_child (comma_chart_value p terminal) target"
    by (rule comma_near_chart_landmine(2)[OF sector exponent2 refl chart step])
qed

theorem comma_source_atom_landmine_physical:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and action: "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop 0 Comma_Terminal_Landmine"
  obtains elapsed terminal where
    "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) =
      (elapsed,terminal,Comma_Round_Landmine 0)"
    "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value p terminal)"
    "\<nexists>target. comma_child (comma_chart_value p terminal) target"
proof -
  obtain elapsed terminal result where receipt:
    "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) = (elapsed,terminal,result)"
    by (cases "comma_symbolic_round_receipt p (Comma_Entry 1 0 x)") auto
  have guarded: "comma_guard_round_result result = Comma_Guarded_Stop 0 Comma_Terminal_Landmine"
    using comma_source_writer_decade_atom[OF offset, of p] action receipt by simp
  have result: "result = Comma_Round_Landmine 0" by (rule comma_guard_round_landmine_exact[OF guarded])
  note exact = receipt[unfolded result]
  have admitted: "comma_round_admitted (Comma_Entry 1 0 x)" using offset by simp
  note physical = comma_symbolic_round_landmine_physical[OF exponent admitted exact]
  show thesis by (rule that[OF exact physical])
qed

ML \<open>
  val checked = @{thms comma_m204_source_terminal_class_check_exact
    comma_m204_source_terminal_class_rejects_open comma_guard_round_landmine_exact
    comma_symbolic_round_landmine_physical comma_source_atom_landmine_physical};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Typed source terminal classes"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in source terminal classes";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped source terminal classes" else ();
\<close>

end
