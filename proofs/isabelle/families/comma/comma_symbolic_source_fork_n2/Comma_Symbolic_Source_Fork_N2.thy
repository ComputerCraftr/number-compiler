theory Comma_Symbolic_Source_Fork_N2
  imports Comma_Symbolic_Source_Fork_Class.Comma_Symbolic_Source_Fork_Class
    Comma_Symbolic_Future_N2_Table_Binding.Comma_M204_N2_Table_Binding
begin

text \<open>First prove the concrete source actions from the checked N2
physical receipts. The first boundary crossing consumes one decade before
the phase-11 Entry action; its lifted stop is therefore two decades from the
original phase-10 boundary. No graph liveness follows from this witness.\<close>

lemma comma_n2_source_atom_phase11:
  "comma_guarded_source_action 0 (comma_offset_orbit 19) 11 =
    Comma_Guarded_Live (comma_offset_orbit 70)"
  using comma_source_writer_decade_atom[where x=19 and p=11]
    comma_symbolic_n2_phase11_round_from_1
  by (simp add: comma_guard_round_result_def comma_decade_root_admitted_def)

lemma comma_n2_source_atom_phase12:
  "comma_guarded_source_action 0 (comma_offset_orbit 70) 12 =
    Comma_Guarded_Stop 0 (Comma_Terminal_Fork 7)"
  using comma_source_writer_decade_atom[where x=70 and p=12]
    comma_symbolic_n2_phase12_round_from_1
  by (simp add: comma_guard_round_result_def)

lemma comma_guarded_stop_extends_left:
  assumes cid: "cid < 46"
    and stop: "comma_guarded_source_action k cid phase = Comma_Guarded_Stop n terminal"
  shows "comma_guarded_source_action (Suc k) cid phase = Comma_Guarded_Stop n terminal"
  using assms by (simp add: comma_guarded_ordered_action_def)

lemma comma_n2_source_phase11_first_stop:
  "comma_guarded_source_action 5 (comma_offset_orbit 19) 11 =
    Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7)"
proof -
  have cid: "comma_offset_orbit 19 < 46" by (rule comma_offset_orbit_bound)
  have first: "comma_guarded_source_action 1 (comma_offset_orbit 19) 11 =
      Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7)"
    using cid comma_n2_source_atom_phase11 comma_n2_source_atom_phase12
    by (simp add: comma_guarded_ordered_action_def)
  have second: "comma_guarded_source_action (Suc 1) (comma_offset_orbit 19) 11 =
      Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7)"
    by (rule comma_guarded_stop_extends_left[OF cid first])
  have third: "comma_guarded_source_action (Suc (Suc 1)) (comma_offset_orbit 19) 11 =
      Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7)"
    by (rule comma_guarded_stop_extends_left[OF cid second])
  have fourth: "comma_guarded_source_action (Suc (Suc (Suc 1))) (comma_offset_orbit 19) 11 =
      Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7)"
    by (rule comma_guarded_stop_extends_left[OF cid third])
  have fifth: "comma_guarded_source_action (Suc (Suc (Suc (Suc 1)))) (comma_offset_orbit 19) 11 =
      Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7)"
    by (rule comma_guarded_stop_extends_left[OF cid fourth])
  have level: "Suc (Suc (Suc (Suc 1))) = 5" by simp
  show ?thesis using fifth by (simp only: level)

qed

theorem comma_m204_n2_fork_class_check:
  shows "comma_m204_source_fork_class_check (Comma_N,2,10)
    (comma_guard_lift_stop 1 (comma_guarded_source_action 5 (comma_offset_orbit 19) 11))"
    and "comma_symbolic_round_receipt 10 (comma_finite_initial (Comma_N,2,10)) =
      (1493080993,Comma_Entry 1 1 19,Comma_Round_Cross (Comma_Entry 1 1 19))"
  using comma_m204_n2_table_checked_binding comma_n2_source_phase11_first_stop
    comma_symbolic_n2_first_crossing
  by (simp_all add: comma_m204_source_fork_class_check_def comma_boundary_valid_def)

lemma comma_m204_fork_check_rejects_nonfork:
  "\<not> comma_m204_source_fork_class_check q (Comma_Guarded_Live c)"
  "\<not> comma_m204_source_fork_class_check q (Comma_Guarded_Stop n Comma_Terminal_Landmine)"
  "\<not> comma_m204_source_fork_class_check q Comma_Guarded_Invalid"
  by (simp_all add: comma_m204_source_fork_class_check_def)

ML \<open>
  val checked = @{thms comma_n2_source_atom_phase11 comma_n2_source_atom_phase12
    comma_guarded_stop_extends_left comma_n2_source_phase11_first_stop
    comma_m204_n2_fork_class_check comma_m204_fork_check_rejects_nonfork};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 source fork checker"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 checker";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 checker proof" else ();
\<close>

end
