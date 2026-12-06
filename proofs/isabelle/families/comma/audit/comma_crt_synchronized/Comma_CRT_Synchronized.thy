theory Comma_CRT_Synchronized
  imports Comma_CRT_Guarded_Verifier.Comma_CRT_Guarded_Verifier
    Comma_CRT_MDD.Comma_CRT_MDD
begin

lemma comma_crt_summary_indexed_view_transport_range:
  assumes selected: "control c = child_control c"
    and current: "summary c = child_summary c"
    and range: "child_control c \<in> Some ` set actions"
    and equal: "list_all (\<lambda>a. case a of
      Comma_Summary_Cross y \<Rightarrow>
        receivers y (comma_summary_clock_next c) = child_receivers y (comma_summary_clock_next c)
    | _ \<Rightarrow> True) actions"
  shows "comma_crt_summary_indexed_view control summary receivers c =
    comma_crt_summary_indexed_view child_control child_summary child_receivers c"
proof (rule comma_crt_summary_indexed_view_transport)
  show "control c = child_control c" by (rule selected)
  show "summary c = child_summary c" by (rule current)
  fix y assume crossing: "child_control c = Some (Comma_Summary_Cross y)"
  have "Comma_Summary_Cross y \<in> set actions" using range crossing by auto
  then show "receivers y (comma_summary_clock_next c) =
      child_receivers y (comma_summary_clock_next c)"
    using equal by (auto simp: list_all_iff)
qed


lemma comma_crt_summary_indexed_view_control:
  assumes "parent c = child c"
  shows "comma_crt_summary_indexed_view parent current receiving c =
    comma_crt_summary_indexed_view child current receiving c"
  using assms by (simp add: comma_crt_summary_indexed_view_def)

lemma comma_crt_summary_indexed_view_stop:
  assumes "control c = Some (Comma_Summary_Stop terminal)"
    and "current c = Some (0,terminal)"
  shows "comma_crt_summary_indexed_view control current receiving c"
  using assms by (simp add: comma_crt_summary_indexed_view_def)

lemma comma_crt_summary_indexed_view_cross:
  assumes "control c = Some (Comma_Summary_Cross y)"
    and "y \<in> set comma_offset_representatives"
    and "current c = map_option (\<lambda>(h,t). (Suc h,t)) (child (comma_summary_clock_next c))"
    and "receiving y (comma_summary_clock_next c) = child (comma_summary_clock_next c)"
  shows "comma_crt_summary_indexed_view control current receiving c"
  using assms by (simp add: comma_crt_summary_indexed_view_def)

definition comma_crt_receiving_closed ::
  "(comma_summary_clock \<Rightarrow> comma_summary_control option) \<Rightarrow>
    (nat \<Rightarrow> comma_summary_clock set) \<Rightarrow> comma_summary_clock \<Rightarrow> bool" where
  "comma_crt_receiving_closed control regions c \<longleftrightarrow>
    (case control c of
       Some (Comma_Summary_Cross y) \<Rightarrow> comma_summary_clock_next c \<in> regions y
     | Some (Comma_Summary_Stop _) \<Rightarrow> True
     | _ \<Rightarrow> False)"

lemma comma_crt_receiving_closed_control:
  assumes "parent c = child c"
  shows "(comma_crt_summary_indexed_view parent current receiving c \<and>
          comma_crt_receiving_closed parent regions c) =
         (comma_crt_summary_indexed_view child current receiving c \<and>
          comma_crt_receiving_closed child regions c)"
proof -
  have row: "comma_crt_summary_indexed_view parent current receiving c =
      comma_crt_summary_indexed_view child current receiving c"
    by (rule comma_crt_summary_indexed_view_control) (rule assms)
  have guard: "comma_crt_receiving_closed parent regions c =
      comma_crt_receiving_closed child regions c"
    using assms by (simp only: comma_crt_receiving_closed_def)
  show ?thesis by (simp only: row guard)
qed

lemma comma_crt_receiving_closed_cross:
  assumes "control c = Some (Comma_Summary_Cross y)"
    and "comma_summary_clock_next c \<in> regions y"
  shows "comma_crt_receiving_closed control regions c"
  using assms by (simp add: comma_crt_receiving_closed_def)

lemma comma_crt_receiving_closed_stop:
  assumes "control c = Some (Comma_Summary_Stop terminal)"
  shows "comma_crt_receiving_closed control regions c"
  using assms by (simp add: comma_crt_receiving_closed_def)

ML_file "../comma_crt_mdd/crt_mdd_proof_utils.ML"
ML_file "../comma_crt_mdd/crt_balanced_table.ML"
ML_file "crt_published_proposal.ML"
ML_file "crt_guard_union.ML"
ML_file "crt_synchronized_check.ML"
ML_file "crt_guard_batch.ML"
ML_file "crt_published_reader_smoke.ML"

local_setup \<open>fn lthy =>
  let val (proofs,scope) = Comma_CRT_Published_Reader_Smoke.check lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_published_reader_smoke", []), proofs) scope) end
\<close>

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "published bounded CRT readers" @{thms comma_crt_published_reader_smoke};
\<close>

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val proofs = Comma_CRT_Synchronized_Replay.smoke ctxt
  in #2 (Local_Theory.note ((Binding.name "comma_crt_synchronized_smoke", []), proofs) lthy) end
\<close>

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "bounded synchronized CRT recurrence" @{thms comma_crt_synchronized_smoke};
\<close>

end
