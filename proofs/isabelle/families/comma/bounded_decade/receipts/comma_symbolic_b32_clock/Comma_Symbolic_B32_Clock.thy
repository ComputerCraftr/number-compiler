theory Comma_Symbolic_B32_Clock
  imports Comma_Symbolic_B32_Programs.Comma_Symbolic_B32_Programs
    Comma_Decade_Orbit.Comma_Phase_Mask_Arithmetic
begin

unbundle bit_operations_syntax

text \<open>The source clock residue and the shared packed phase class have the
same complete 924-bit support. This equality enables the checked packed guard
constructor to serve the source action without inspecting source occurrences.\<close>

lemma comma_guard_residue_high_bit:
  assumes period: "0<period" and slot: "slot<period" and high: "924\<le>phase"
  shows "\<not> bit (comma_guard_residue period slot) phase"
proof
  assume "bit (comma_guard_residue period slot) phase"
  then obtain j where j: "j<924 div period" and phase: "phase=slot+j*period"
    by (auto simp: comma_guard_residue_def comma_guard_fold_bits)
  have next_bound: "j+1 \<le> 924 div period" using j by simp
  have product: "(j+1)*period \<le> (924 div period)*period"
    by (rule mult_right_mono[OF next_bound]) simp
  have limit: "(924 div period)*period \<le> 924" by simp
  have "slot+j*period < (j+1)*period" using slot by (simp add: algebra_simps)
  with phase product limit high show False by arith
qed

lemma comma_guard_residue_phase_class:
  assumes period: "0<period" "period dvd 924" and slot: "slot<period"
  shows "comma_guard_residue period slot = comma_phase_class period 0 slot"
proof (rule bit_eqI)
  fix phase
  show "bit (comma_guard_residue period slot) phase =
    bit (comma_phase_class period 0 slot) phase"
  proof (cases "phase<924")
    case True
    then show ?thesis using comma_guard_residue_bit[OF period True slot]
      by (simp add: comma_phase_class_def comma_phase_mask_bit)
  next
    case False
    then have high: "924\<le>phase" by simp
    show ?thesis using comma_guard_residue_high_bit[OF period(1) slot high] False
      by (simp add: comma_phase_class_def comma_phase_mask_bit)
  qed
qed

ML_file "guarded_clock_conversion.ML"

ML \<open>
  val checked = @{thms comma_guard_residue_high_bit comma_guard_residue_phase_class};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Source clock packed guard" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle in clock guard";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped clock guard" else ();
\<close>
end
