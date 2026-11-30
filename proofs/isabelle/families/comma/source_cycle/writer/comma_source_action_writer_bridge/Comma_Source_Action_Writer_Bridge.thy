theory Comma_Source_Action_Writer_Bridge
  imports Comma_Symbolic_First_Sector_Writer.Comma_Symbolic_Crossing_Composition
    Comma_Source_Guarded_Join.Comma_Source_Dyadic_Levels
begin

lemma comma_source_writer_decade_atom:
  assumes offset: "x \<le> 90"
  shows "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924) =
    comma_guard_round_result (snd (snd (comma_symbolic_round_receipt p (Comma_Entry 1 0 x))))"
proof -
  have phase: "p mod 924 < 924" by simp
  note source = comma_direct_program_source_action[OF phase offset]
  have orbit_bound: "comma_offset_orbit x < 46" by (rule comma_offset_orbit_bound)
  have round_result: "comma_guard_round_result
      (comma_decisive_endpoint_round (p mod 924) (Comma_Entry 1 0 x)) =
    comma_guard_class_result (comma_phase_classify_decade_control comma_offset_orbit
      (comma_decade_decode (p mod 924)
        (comma_decisive_endpoint_round (p mod 924) (Comma_Entry 1 0 x))))"
    by (rule comma_guard_round_result_phase)
  show ?thesis
    using source orbit_bound round_result
    by (simp add: comma_symbolic_round_receipt_control)
qed

theorem comma_source_boundary_crossing_receiver:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "snd (snd q) = p mod 924"
    and crossing: "comma_symbolic_round_receipt p (comma_finite_initial q) =
      (elapsed,terminal,Comma_Round_Cross terminal)"
  obtains x where
    "x \<le> 90"
    "terminal = Comma_Entry 1 1 x"
    "comma_literal_path elapsed (comma_boundary_value q p)
      (comma_chart_value (Suc p) (Comma_Entry 1 0 x))"
    "comma_offset_orbit x < 46"
    "comma_guarded_source_action 0 (comma_offset_orbit x) ((snd (snd q)+1) mod 924) =
      comma_guard_round_result
        (snd (snd (comma_symbolic_round_receipt (Suc p) (Comma_Entry 1 0 x))))"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    and delta: "comma_round_delta (comma_finite_initial q) = 0"
    using valid by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)+
  have round: "comma_decisive_endpoint_round (p mod 924) (comma_finite_initial q) =
    Comma_Round_Cross terminal"
    using comma_symbolic_round_receipt_control[of p "comma_finite_initial q"] crossing by simp
  obtain x where x: "x \<le> 90" and terminal: "terminal = Comma_Entry 1 1 x"
    using comma_decisive_cross_shape[OF admitted round] delta by auto
  have rebase: "comma_chart_value p terminal = comma_chart_value (Suc p) (Comma_Entry 1 0 x)"
    by (simp add: terminal comma_chart_value_def)
  have path: "comma_literal_path elapsed (comma_boundary_value q p)
    (comma_chart_value (Suc p) (Comma_Entry 1 0 x))"
    using comma_symbolic_round_receipt_physical[OF exponent admitted] crossing rebase
      comma_chart_initial_refines_boundary[OF valid, of p] by simp
  have cid: "comma_offset_orbit x < 46" by (rule comma_offset_orbit_bound)
  have receiver_phase: "(Suc p) mod 924 = (snd (snd q)+1) mod 924"
    by (simp only: phase mod_add_left_eq Suc_eq_plus1)
  have receiver: "comma_guarded_source_action 0 (comma_offset_orbit x) ((snd (snd q)+1) mod 924) =
    comma_guard_round_result (snd (snd (comma_symbolic_round_receipt (Suc p) (Comma_Entry 1 0 x))))"
    using comma_source_writer_decade_atom[OF x, of "Suc p"] by (simp only: receiver_phase)
  show thesis by (rule that[OF x terminal path cid receiver])
qed

ML \<open>
  val checked = @{thms comma_source_writer_decade_atom comma_source_boundary_crossing_receiver};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Symbolic boundary receiver"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in boundary receiver";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped boundary receiver proof" else ();
\<close>
end
