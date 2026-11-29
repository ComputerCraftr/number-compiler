theory Comma_Symbolic_Full_Source_Complement
  imports Comma_Symbolic_Full_Source_Bucket.Comma_Symbolic_Full_Source_Bucket
begin

unbundle bit_operations_syntax

text \<open>The bad receipt need only preserve phase selections. Its literal
supports are ORed and removed from the 924-bit domain; full extraction is
then necessary only for the remaining, necessarily Stop, phases.\<close>

definition comma_bad_support where
  "comma_bad_support rows = comma_source_support_union (map fst rows)"

definition comma_stop_support where
  "comma_stop_support rows = mask 924 XOR comma_bad_support rows"

lemma comma_bad_support_point:
  "bit (comma_bad_support rows) phase =
    (\<exists>guard out. (guard,out) \<in> set rows \<and> bit guard phase)"
  by (auto simp: comma_bad_support_def comma_source_support_union_bit image_iff split: prod.splits;
    metis fst_conv)

lemma comma_bad_support_from_receipt:
  assumes receipt: "comma_guarded_phase_equiv bad
    (comma_guarded_bad_round_rows program shift (mask 924))"
    and phase: "phase < 924"
  shows "bit (comma_bad_support bad) phase =
    comma_guarded_bad (comma_guard_round_result (comma_semantic_phase_program_round phase program shift))"
proof -
  let ?action = "comma_guard_round_result (comma_semantic_phase_program_round phase program shift)"
  have point: "(\<exists>g. (g,out) \<in> set bad \<and> bit g phase) =
      (out = ?action \<and> comma_guarded_bad out)" for out
    using receipt phase comma_guarded_bad_round_rows_point[OF phase, of out program shift "mask 924"]
    by (auto simp: comma_guarded_phase_equiv_def bit_mask_iff)
  show ?thesis unfolding comma_bad_support_point
  proof (rule iffI)
    assume "\<exists>guard out. (guard,out) \<in> set bad \<and> bit guard phase"
    then obtain guard out where cell: "(guard,out) \<in> set bad" "bit guard phase"
      by blast
    have witness: "\<exists>g. (g,out) \<in> set bad \<and> bit g phase"
      by (rule exI[of _ guard], rule conjI[OF cell])
    have selected: "out = ?action \<and> comma_guarded_bad out"
      by (rule iffD1[OF point[of out] witness])
    have output_eq: "out = ?action" by (rule conjunct1[OF selected])
    have bad_output: "comma_guarded_bad out" by (rule conjunct2[OF selected])
    show "comma_guarded_bad ?action" by (subst output_eq[symmetric], rule bad_output)
  next
    assume bad: "comma_guarded_bad ?action"
    have "\<exists>g. (g,?action) \<in> set bad \<and> bit g phase"
      by (rule iffD2[OF point[of ?action]], rule conjI[OF refl bad])
    then obtain guard where witness: "(guard,?action) \<in> set bad \<and> bit guard phase"
      by (rule exE)
    show "\<exists>guard out. (guard,out) \<in> set bad \<and> bit guard phase"
      by (rule exI[of _ guard], rule exI[of _ "?action"], rule witness)
  qed
qed

lemma comma_stop_support_from_receipt:
  assumes receipt: "comma_guarded_phase_equiv bad
    (comma_guarded_bad_round_rows program shift (mask 924))"
    and phase: "phase < 924"
  shows "bit (comma_stop_support bad) phase =
    (\<not> comma_guarded_bad (comma_guard_round_result (comma_semantic_phase_program_round phase program shift)))"
  unfolding comma_stop_support_def
  using comma_bad_support_from_receipt[OF receipt phase] phase
  by (simp add: bit_xor_iff bit_mask_iff)

theorem comma_full_round_from_bad_and_stop:
  assumes bad: "comma_guarded_phase_equiv bad
      (comma_guarded_bad_round_rows program shift (mask 924))"
    and stop: "comma_guarded_phase_equiv stops
      (comma_guarded_full_round_rows program shift (comma_stop_support bad))"
  shows "comma_guarded_phase_equiv (bad @ stops)
    (comma_guarded_full_round_rows program shift (mask 924))"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  let ?action = "comma_guard_round_result (comma_semantic_phase_program_round phase program shift)"
  have bp: "(\<exists>g. (g,out) \<in> set bad \<and> bit g phase) =
      (out = ?action \<and> comma_guarded_bad out)"
    using bad phase comma_guarded_bad_round_rows_point[OF phase, of out program shift "mask 924"]
    by (auto simp: comma_guarded_phase_equiv_def bit_mask_iff)
  have sp: "(\<exists>g. (g,out) \<in> set stops \<and> bit g phase) =
      (out = ?action \<and> \<not> comma_guarded_bad ?action)"
    using stop phase comma_full_round_rows_point[OF phase, of out program shift "comma_stop_support bad"]
      comma_stop_support_from_receipt[OF bad phase]
    by (auto simp: comma_guarded_phase_equiv_def)
  have fp: "(\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift (mask 924)) \<and> bit g phase) =
      (out = ?action)"
    using comma_full_round_rows_point[OF phase, of out program shift "mask 924"] phase
    by (simp add: bit_mask_iff)
  show "(\<exists>g. (g,out) \<in> set (bad @ stops) \<and> bit g phase) =
    (\<exists>g. (g,out) \<in> set (comma_guarded_full_round_rows program shift (mask 924)) \<and> bit g phase)"
    using bp sp fp by auto
qed

ML \<open>
  val checked = @{thms comma_bad_support_point comma_bad_support_from_receipt
    comma_stop_support_from_receipt comma_full_round_from_bad_and_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full source complementary support"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "source complement uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "source complement skips proof" else ();
\<close>
end
