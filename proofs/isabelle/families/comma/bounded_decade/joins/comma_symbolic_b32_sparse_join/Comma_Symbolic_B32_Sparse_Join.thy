theory Comma_Symbolic_B32_Sparse_Join
  imports Comma_Source_Guarded_Join.Comma_Source_Bad_Guard
begin

unbundle bit_operations_syntax

text \<open>Small source-join receipts for literal bad rows. These equations preserve
ordered cells and obtain every guard from the existing checked mask operators.\<close>

lemma comma_sparse_receiver_nil:
  "comma_guarded_receiver n incoming [] = []"
  by (simp add: comma_guarded_receiver_def)

lemma comma_sparse_receiver_cons:
  "comma_guarded_receiver n incoming ((guard,result) # rest) =
    (if incoming AND comma_rotate_phase n guard = 0 then []
     else [(incoming AND comma_rotate_phase n guard, comma_guard_lift_stop n result)]) @
    comma_guarded_receiver n incoming rest"
  by (simp add: comma_guarded_receiver_def)

lemma comma_sparse_join_nil:
  "comma_guarded_decade_join n [] right = []"
  by (simp add: comma_guarded_decade_join_def)

lemma comma_sparse_join_live:
  "comma_guarded_decade_join n ((guard,Comma_Guarded_Live child) # rest) right =
    comma_guarded_receiver n guard (right child) @ comma_guarded_decade_join n rest right"
  by (simp add: comma_guarded_decade_join_def)

lemma comma_sparse_join_invalid:
  "comma_guarded_decade_join n ((guard,Comma_Guarded_Invalid) # rest) right =
    (guard,Comma_Guarded_Invalid) # comma_guarded_decade_join n rest right"
  by (simp add: comma_guarded_decade_join_def)

definition comma_guarded_phase_equiv ::
  "(nat \<times> comma_guarded_decade) list \<Rightarrow> (nat \<times> comma_guarded_decade) list \<Rightarrow> bool" where
  "comma_guarded_phase_equiv left right \<longleftrightarrow>
    (\<forall>phase<924. \<forall>out.
      (\<exists>g. (g,out) \<in> set left \<and> bit g phase) =
      (\<exists>g. (g,out) \<in> set right \<and> bit g phase))"

lemma comma_guarded_phase_equiv_merge:
  "comma_guarded_phase_equiv ((a,out) # (b,out) # rest) ((a OR b,out) # rest)"
  by (auto simp: comma_guarded_phase_equiv_def bit_or_iff)

lemma comma_guarded_phase_equiv_bad:
  assumes "comma_guarded_phase_equiv left right"
  shows "comma_guarded_phase_equiv (comma_guarded_bad_rows left) (comma_guarded_bad_rows right)"
  using assms by (auto simp: comma_guarded_phase_equiv_def comma_guarded_bad_rows_def)

lemma comma_guarded_phase_equiv_join:
  assumes left: "comma_guarded_phase_equiv left left'"
    and right: "\<And>child. comma_guarded_phase_equiv (right child) (right' child)"
  shows "comma_guarded_phase_equiv (comma_guarded_decade_join n left right)
    (comma_guarded_decade_join n left' right')"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase < 924"
  have l: "(\<exists>g. (g,result) \<in> set left \<and> bit g phase) =
      (\<exists>g. (g,result) \<in> set left' \<and> bit g phase)" for result
    using left phase by (auto simp: comma_guarded_phase_equiv_def)
  have r: "(\<exists>g. (g,result) \<in> set (right child) \<and> bit g ((phase+n) mod 924)) =
      (\<exists>g. (g,result) \<in> set (right' child) \<and> bit g ((phase+n) mod 924))" for child result
    using right[of child] by (auto simp: comma_guarded_phase_equiv_def)
  show "(\<exists>g. (g,out) \<in> set (comma_guarded_decade_join n left right) \<and> bit g phase) =
      (\<exists>g. (g,out) \<in> set (comma_guarded_decade_join n left' right') \<and> bit g phase)"
    unfolding comma_guarded_join_point[OF phase] using l r by blast
qed

lemma comma_guarded_phase_equiv_empty_stop:
  assumes exact: "comma_guarded_rows_exact full action"
    and bad: "comma_guarded_phase_equiv rows (comma_guarded_bad_rows full)"
    and empty: "comma_guarded_phase_equiv rows []"
    and phase: "phase < 924"
  shows "\<exists>elapsed terminal. action phase = Comma_Guarded_Stop elapsed terminal"
proof -
  have selected: "\<exists>g. (g, action phase) \<in> set full \<and> bit g phase"
    using exact phase by (auto simp: comma_guarded_rows_exact_def)
  have not_bad: "\<not> comma_guarded_bad (action phase)"
  proof
    assume bad_action: "comma_guarded_bad (action phase)"
    have "\<exists>g. (g,action phase) \<in> set (comma_guarded_bad_rows full) \<and> bit g phase"
      using selected bad_action by (auto simp: comma_guarded_bad_rows_def)
    with bad empty phase show False by (auto simp: comma_guarded_phase_equiv_def)
  qed
  then show ?thesis by (cases "action phase") auto
qed

lemma comma_guarded_phase_equiv_level_stop:
  assumes empty: "comma_guarded_phase_equiv rows []"
    and level: "comma_guarded_phase_equiv rows (comma_guarded_bad_levels k ! cid)"
    and cid: "cid < 46" and phase: "phase < 924"
  shows "\<exists>elapsed terminal. comma_guarded_source_action k cid phase =
    Comma_Guarded_Stop elapsed terminal"
proof -
  have bad: "comma_guarded_bad_levels k ! cid =
      comma_guarded_bad_rows (comma_guarded_source_levels k ! cid)"
    using comma_guarded_bad_levels_correspond[of k] cid
    by (simp add: comma_guarded_source_level_size nth_map)
  show ?thesis
    by (rule comma_guarded_phase_equiv_empty_stop
        [OF comma_guarded_source_levels_exact[OF cid] _ empty phase])
       (use level bad in simp)
qed

ML \<open>
  val checked = @{thms comma_sparse_receiver_nil comma_sparse_receiver_cons
    comma_sparse_join_nil comma_sparse_join_live comma_sparse_join_invalid
    comma_guarded_phase_equiv_merge comma_guarded_phase_equiv_bad comma_guarded_phase_equiv_join
    comma_guarded_phase_equiv_empty_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse source join receipts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths @
      ["Comma_C1_", "comma_c1_", "comma_round_close"]) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "sparse source join depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "sparse source join contains skipped proofs" else ();
\<close>

ML \<open>
  val checked = @{thms comma_guarded_phase_equiv_level_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Phase-equivalent source closure"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "source phase closure depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "source phase closure contains skipped proofs" else ();
\<close>
end
