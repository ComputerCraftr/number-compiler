theory Comma_Symbolic_Future_Mask_Rows
  imports Comma_Symbolic_Future_Phase_Masks.Comma_Symbolic_Future_Phase_Masks
begin

unbundle bit_operations_syntax

text \<open>Aggregate all guards with the same typed outcome. The source rows
are inputs to this bridge, not an authority: the final theorem explicitly
requires their pointwise equality with the physical boundary stop function.\<close>

fun comma_future_outcome_mask ::
  "(nat \<times> comma_guarded_decade) list \<Rightarrow> comma_guarded_decade \<Rightarrow> nat" where
  "comma_future_outcome_mask [] action = 0"
| "comma_future_outcome_mask ((guard,out) # rows) action =
    (if out = action then guard OR comma_future_outcome_mask rows action
     else comma_future_outcome_mask rows action)"

lemma comma_future_outcome_mask_bit:
  "bit (comma_future_outcome_mask rows action) p \<longleftrightarrow>
    (\<exists>guard. (guard,action) \<in> set rows \<and> bit guard p)"
  by (induction rows) (auto simp: bit_or_iff split: prod.splits if_splits)

definition comma_future_bit_support ::
  "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat) \<Rightarrow>
    comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat set" where
  "comma_future_bit_support masks kind a cid = {p \<in> {0..<924}. bit (masks kind a cid) p}"

definition comma_future_row_outcomes ::
  "(comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> comma_guarded_decade) list) \<Rightarrow>
    comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_guarded_decade \<Rightarrow> nat set" where
  "comma_future_row_outcomes rows kind a action =
    {p \<in> {0..<924}. bit (comma_future_outcome_mask (rows kind a) action) p}"

lemma comma_future_row_outcomes_exact:
  assumes rows_exact: "\<And>kind a action p. p < 924 \<Longrightarrow>
    (\<exists>guard. (guard,action) \<in> set (rows kind a) \<and> bit guard p) \<longleftrightarrow>
      stop kind a p = action"
    and phase: "p < 924"
  shows "p \<in> comma_future_row_outcomes rows kind a action \<longleftrightarrow> stop kind a p = action"
  using rows_exact[where kind=kind and a=a and action=action, OF phase]
  by (simp add: comma_future_row_outcomes_def comma_future_outcome_mask_bit phase)

lemma comma_future_empty_guard_intersection:
  fixes source outcome :: nat
  assumes empty: "source AND outcome = 0"
  shows "{p \<in> {0..<924}. bit source p} \<inter> {p \<in> {0..<924}. bit outcome p} = {}"
proof (rule equals0I)
  fix p
  assume "p \<in> {p \<in> {0..<924}. bit source p} \<inter> {p \<in> {0..<924}. bit outcome p}"
  then have "bit (source AND outcome) p" by (simp add: bit_and_iff)
  then show False by (simp add: empty bit_iff_odd)
qed

lemma comma_future_ordered_guard_subset:
  fixes source outcome target :: nat
  assumes checked: "(source AND outcome) AND comma_rotate_phase n target = source AND outcome"
  shows "{p \<in> {0..<924}. bit source p} \<inter> {p \<in> {0..<924}. bit outcome p}
    \<subseteq> comma_m204_phase_shift_preimage n {p \<in> {0..<924}. bit target p}"
proof (rule subsetI)
  fix p
  assume active: "p \<in> {p \<in> {0..<924}. bit source p} \<inter> {p \<in> {0..<924}. bit outcome p}"
  have phase: "p < 924" using active by simp
  have source: "bit (source AND outcome) p" using active by (simp add: bit_and_iff)
  have joined: "bit ((source AND outcome) AND comma_rotate_phase n target) p"
    using source by (simp only: checked)
  have rotated: "bit (comma_rotate_phase n target) p" using joined by (simp add: bit_and_iff)
  show "p \<in> comma_m204_phase_shift_preimage n {p \<in> {0..<924}. bit target p}"
    using rotated phase by (simp add: comma_m204_phase_shift_preimage_def comma_guard_rotate_phase_bit)
qed

theorem comma_future_mask_rows_source_locale:
  fixes masks :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"
    and rows :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> (nat \<times> comma_guarded_decade) list"
    and stop :: "comma_boundary_kind \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> comma_guarded_decade"
  assumes graph: "comma_symbolic_future_graph {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots"
    and cert: "comma_m204_phase_mask_certificate (comma_future_bit_support masks) (comma_future_row_outcomes rows)"
    and masks_exact: "\<And>kind a cid p. p < 924 \<Longrightarrow>
      bit (masks kind a cid) p \<longleftrightarrow>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    and rows_exact: "\<And>kind a action p. p < 924 \<Longrightarrow>
      (\<exists>guard. (guard,action) \<in> set (rows kind a) \<and> bit guard p) \<longleftrightarrow>
        stop kind a p = action"
  shows "comma_symbolic_future_source {0..<4716} (set comma_m204_graph_live) comma_m204_graph_slots
    comma_boundary_valid comma_m204_boundary_class
      (\<lambda>q. comma_symbolic_boundary_slots q (case q of (kind,a,p) \<Rightarrow> stop kind a p))"
proof (rule comma_m204_mask_checked_source_locale[OF graph cert])
  fix kind :: comma_boundary_kind and a cid p :: nat
  assume phase: "p < 924"
  show "p \<in> comma_future_bit_support masks kind a cid \<longleftrightarrow>
    comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots (kind,a,p) = Some cid"
    using masks_exact[where kind=kind and a=a and cid=cid, OF phase] phase by (simp add: comma_future_bit_support_def)
next
  fix kind :: comma_boundary_kind and a :: nat and action :: comma_guarded_decade and p :: nat
  assume phase: "p < 924"
  show "p \<in> comma_future_row_outcomes rows kind a action \<longleftrightarrow> stop kind a p = action"
    by (rule comma_future_row_outcomes_exact[OF rows_exact phase])
qed

ML \<open>
  val checked = @{thms comma_future_outcome_mask_bit comma_future_row_outcomes_exact
    comma_future_empty_guard_intersection comma_future_ordered_guard_subset
    comma_future_mask_rows_source_locale};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Aggregate exact source outcome guards" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Aggregate source outcome guards"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
