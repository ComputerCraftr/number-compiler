theory Comma_CRT_Summary_View
  imports Comma_CRT_Guarded_Laws.Comma_CRT_Guarded_Laws
begin

text \<open>A local view retains the actual crossing label, its receiving
summary, and both components of the recurrence. An absent read is false.\<close>

definition comma_crt_summary_step_view ::
  "(comma_summary_clock \<Rightarrow> comma_summary_control option) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> (nat \<times> comma_decade_terminal) option) \<Rightarrow>
   nat \<Rightarrow> (comma_summary_clock \<Rightarrow> (nat \<times> comma_decade_terminal) option) \<Rightarrow>
   comma_summary_clock \<Rightarrow> bool" where
  "comma_crt_summary_step_view control current target receiving c \<longleftrightarrow>
    (case control c of
       Some (Comma_Summary_Stop t) \<Rightarrow> current c = Some (0,t)
     | Some (Comma_Summary_Cross y) \<Rightarrow>
         y = target \<and> y \<in> set comma_offset_representatives \<and>
         current c = map_option (\<lambda>(h,t). (Suc h,t))
           (receiving (comma_summary_clock_next c))
     | _ \<Rightarrow> False)"

definition comma_crt_summary_indexed_view ::
  "(comma_summary_clock \<Rightarrow> comma_summary_control option) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> (nat \<times> comma_decade_terminal) option) \<Rightarrow>
   (nat \<Rightarrow> comma_summary_clock \<Rightarrow> (nat \<times> comma_decade_terminal) option) \<Rightarrow>
   comma_summary_clock \<Rightarrow> bool" where
  "comma_crt_summary_indexed_view control current receiving c \<longleftrightarrow>
    (case control c of
       Some (Comma_Summary_Stop t) \<Rightarrow> current c = Some (0,t)
     | Some (Comma_Summary_Cross y) \<Rightarrow>
         y \<in> set comma_offset_representatives \<and>
         current c = map_option (\<lambda>(h,t). (Suc h,t))
           (receiving y (comma_summary_clock_next c))
     | _ \<Rightarrow> False)"

lemma comma_crt_summary_step_view_sound:
  assumes view: "comma_crt_summary_step_view control_read current_read target receiving_read c"
    and control: "control_read c = Some (control c x)"
    and current: "current_read c = Some (summary c x)"
    and receiving: "receiving_read (comma_summary_clock_next c) =
      Some (summary (comma_summary_clock_next c) target)"
  shows "comma_summary_graph_step control summary c x"
  using assms
  by (auto simp: comma_crt_summary_step_view_def comma_summary_graph_step_def
    split: option.splits comma_summary_control.splits prod.splits; metis fst_conv snd_conv)

lemma comma_crt_summary_step_view_cross:
  assumes action: "control c = Some (Comma_Summary_Cross target)"
    and representative: "target \<in> set comma_offset_representatives"
    and compared: "current c = map_option (\<lambda>(h,t). (Suc h,t))
      (receiving (comma_summary_clock_next c))"
  shows "comma_crt_summary_step_view control current target receiving c"
  using action representative compared by (simp add: comma_crt_summary_step_view_def)

lemma comma_crt_summary_indexed_view_transport:
  assumes selected: "control c = child_control c"
    and current: "summary c = child_summary c"
    and receiving:
      "\<And>y. child_control c = Some (Comma_Summary_Cross y) \<Longrightarrow>
        receivers y (comma_summary_clock_next c) = child_receivers y (comma_summary_clock_next c)"
  shows "comma_crt_summary_indexed_view control summary receivers c =
    comma_crt_summary_indexed_view child_control child_summary child_receivers c"
proof (cases "child_control c")
  case None
  then show ?thesis using selected by (simp add: comma_crt_summary_indexed_view_def)
next
  case (Some outcome)
  then show ?thesis
    using selected current receiving
    by (cases outcome) (simp_all add: comma_crt_summary_indexed_view_def)
qed

lemma comma_crt_summary_indexed_view_selected_sound:
  assumes view: "comma_crt_summary_indexed_view control_read current_read receiver c"
    and control: "control_read c = Some (control c x)"
    and current: "current_read c = Some (summary c x)"
    and receiving: "\<And>y. control c x = Comma_Summary_Cross y \<Longrightarrow>
      y \<in> set comma_offset_representatives \<Longrightarrow>
      receiver y (comma_summary_clock_next c) = Some (summary (comma_summary_clock_next c) y)"
  shows "comma_summary_graph_step control summary c x"
  using assms by (cases "control c x"; auto simp: comma_crt_summary_indexed_view_def
    comma_summary_graph_step_def split: prod.splits; metis fst_conv snd_conv)

lemma comma_crt_summary_indexed_view_sound:
  assumes view: "comma_crt_summary_indexed_view control_read current_read receiver c"
    and control: "control_read c = Some (control c x)"
    and current: "current_read c = Some (summary c x)"
    and receiving: "\<And>y. y \<in> set comma_offset_representatives \<Longrightarrow>
      receiver y (comma_summary_clock_next c) = Some (summary (comma_summary_clock_next c) y)"
  shows "comma_summary_graph_step control summary c x"
proof (rule comma_crt_summary_indexed_view_selected_sound
    [where control_read=control_read and current_read=current_read and receiver=receiver])
  show "comma_crt_summary_indexed_view control_read current_read receiver c" by (rule view)
  show "control_read c = Some (control c x)" by (rule control)
  show "current_read c = Some (summary c x)" by (rule current)
  fix y assume "control c x = Comma_Summary_Cross y"
    and representative: "y \<in> set comma_offset_representatives"
  show "receiver y (comma_summary_clock_next c) =
      Some (summary (comma_summary_clock_next c) y)"
    by (rule receiving[OF representative])
qed

text \<open>The local recurrence is separate from reader coverage. In particular,
equality of two absent summaries at a crossing supplies neither payload.\<close>

lemma comma_crt_summary_indexed_view_covered:
  assumes view: "comma_crt_summary_indexed_view (controls x) (summaries x) summaries c"
    and clock: "comma_summary_clock_admitted c"
    and representative: "x \<in> set comma_offset_representatives"
    and control: "controls x c \<noteq> None"
    and summary: "\<And>y q. y \<in> set comma_offset_representatives \<Longrightarrow>
      comma_summary_clock_admitted q \<Longrightarrow> summaries y q \<noteq> None"
  shows "comma_summary_graph_step (\<lambda>q y. the (controls y q))
    (\<lambda>q y. the (summaries y q)) c x"
proof (rule comma_crt_summary_indexed_view_sound[OF view])
  show "controls x c = Some (the (controls x c))"
    using control by (cases "controls x c") simp_all
  show "summaries x c = Some (the (summaries x c))"
    using summary[OF representative clock] by (cases "summaries x c") simp_all
  fix y assume y: "y \<in> set comma_offset_representatives"
  have advanced: "comma_summary_clock_admitted (comma_summary_clock_next c)"
    by (simp add: comma_summary_clock_admitted_def comma_summary_clock_next_def)
  show "summaries y (comma_summary_clock_next c) =
      Some (the (summaries y (comma_summary_clock_next c)))"
    using summary[OF y advanced] by (cases "summaries y (comma_summary_clock_next c)") simp_all
qed


text \<open>The physical source premise and recurrence view must use the same
published control reader. Coverage is still required for the current and
all potentially selected receiving summaries.\<close>

lemma comma_crt_summary_source_view_covered:
  assumes view: "comma_crt_summary_indexed_view (controls x) (summaries x) summaries c"
    and clock: "comma_summary_clock_admitted c"
    and representative: "x \<in> set comma_offset_representatives"
    and source: "controls x c = Some (physical c x)"
    and summary: "\<And>y q. y \<in> set comma_offset_representatives \<Longrightarrow>
      comma_summary_clock_admitted q \<Longrightarrow> summaries y q \<noteq> None"
  shows "comma_summary_graph_step physical (\<lambda>q y. the (summaries y q)) c x"
proof (rule comma_crt_summary_indexed_view_sound)
  show "comma_crt_summary_indexed_view (controls x) (summaries x) summaries c" by (rule view)
  show "controls x c = Some (physical c x)" by (rule source)
  show "summaries x c = Some (the (summaries x c))"
    using summary[OF representative clock] by (cases "summaries x c") simp_all
  fix y assume y: "y \<in> set comma_offset_representatives"
  have advanced: "comma_summary_clock_admitted (comma_summary_clock_next c)"
    by (simp add: comma_summary_clock_admitted_def comma_summary_clock_next_def)
  show "summaries y (comma_summary_clock_next c) =
      Some (the (summaries y (comma_summary_clock_next c)))"
    using summary[OF y advanced] by (cases "summaries y (comma_summary_clock_next c)") simp_all
qed

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "CRT current and receiving summary views"
    @{thms comma_crt_summary_step_view_sound comma_crt_summary_step_view_cross
      comma_crt_summary_indexed_view_transport comma_crt_summary_indexed_view_selected_sound
      comma_crt_summary_indexed_view_sound
      comma_crt_summary_indexed_view_covered comma_crt_summary_source_view_covered};
\<close>

end
