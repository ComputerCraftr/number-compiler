theory Comma_CRT_Semantic_Summary
  imports Comma_CRT_Summary_Interface.Comma_CRT_Summary_Interface
    Comma_Semantic_Boundary.Comma_Semantic_Boundary
begin

text \<open>A single admitted graph supplies both the crossing height and the
ordered terminal to the semantic boundary consumer.  The hypotheses require
source control and recurrence over the same graph; they are not certificates
that a particular graph has been issued.\<close>

definition comma_crt_summary_state_region ::
  "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
    comma_decade_state \<Rightarrow> bool" where
  "comma_crt_summary_state_region region s =
    (case s of Comma_Decade r x \<Rightarrow>
      comma_decade_admitted s \<and>
      region (comma_summary_clock_of r) (comma_offset_representative x))"

text \<open>A slice checks source rows against a common graph and receiving region.
A Cross may leave its source slice, but must remain in the receiving region.
The region is checked when these obligations hold for every row it covers.\<close>

definition comma_crt_summary_slice_checked ::
  "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> nat \<Rightarrow> comma_summary_control) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> nat \<Rightarrow> nat \<times> comma_decade_terminal) \<Rightarrow> bool"
  where
  "comma_crt_summary_slice_checked slice region control summary \<longleftrightarrow>
    (\<forall>r x. r < 924 \<longrightarrow> x \<in> set comma_offset_representatives \<longrightarrow>
      slice (comma_summary_clock_of r) x \<longrightarrow>
      control (comma_summary_clock_of r) x =
        comma_project_summary_control (comma_decade_control (Comma_Decade r x))) \<and>
    (\<forall>c x. comma_summary_clock_admitted c \<longrightarrow>
      x \<in> set comma_offset_representatives \<longrightarrow> slice c x \<longrightarrow>
      comma_summary_graph_step control summary c x) \<and>
    (\<forall>c x y. comma_summary_clock_admitted c \<longrightarrow>
      x \<in> set comma_offset_representatives \<longrightarrow> slice c x \<longrightarrow>
      control c x = Comma_Summary_Cross y \<longrightarrow>
      region (comma_summary_clock_next c) y)"

definition comma_crt_summary_region_checked ::
  "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> nat \<Rightarrow> comma_summary_control) \<Rightarrow>
   (comma_summary_clock \<Rightarrow> nat \<Rightarrow> nat \<times> comma_decade_terminal) \<Rightarrow> bool"
  where
  "comma_crt_summary_region_checked region control summary \<longleftrightarrow>
    comma_crt_summary_slice_checked region region control summary"

lemma comma_crt_summary_slice_from_slices:
  assumes cover: "\<And>c x. slice c x \<Longrightarrow> \<exists>part\<in>set slices. part c x"
    and checked: "\<And>part. part \<in> set slices \<Longrightarrow>
      comma_crt_summary_slice_checked part region control summary"
  shows "comma_crt_summary_slice_checked slice region control summary"
  using cover checked unfolding comma_crt_summary_slice_checked_def by blast

lemma comma_crt_summary_region_from_slices:
  assumes cover: "\<And>c x. region c x \<Longrightarrow> \<exists>slice\<in>set slices. slice c x"
    and checked: "\<And>slice. slice \<in> set slices \<Longrightarrow>
      comma_crt_summary_slice_checked slice region control summary"
  shows "comma_crt_summary_region_checked region control summary"
  unfolding comma_crt_summary_region_checked_def
  by (rule comma_crt_summary_slice_from_slices[OF cover checked])

lemma comma_crt_summary_region_continue_closed:
  assumes checked: "comma_crt_summary_region_checked region control summary"
    and source: "comma_crt_summary_state_region region s"
    and continued: "comma_decade_control s = Comma_Decade_Continue t"
  shows "comma_crt_summary_state_region region t"
proof -
  obtain r x where state: "s = Comma_Decade r x" by (cases s) auto
  obtain r' x' where target: "t = Comma_Decade r' x'" by (cases t) auto
  have admitted: "comma_decade_admitted (Comma_Decade r x)"
    using source by (simp add: state comma_crt_summary_state_region_def)
  have phase_bound: "r < 924" and offset_bound: "x \<le> 90"
    using admitted by (simp_all add: comma_decade_admitted.simps)
  let ?y = "comma_offset_representative x"
  have representative: "?y \<in> set comma_offset_representatives"
    by (rule comma_offset_representative_in_list)
  have canonical_region: "region (comma_summary_clock_of r) ?y"
    using source by (simp add: state comma_crt_summary_state_region_def)
  have control_on_region:
    "\<And>p z. p < 924 \<Longrightarrow> z \<in> set comma_offset_representatives \<Longrightarrow>
      region (comma_summary_clock_of p) z \<Longrightarrow>
      control (comma_summary_clock_of p) z =
        comma_project_summary_control (comma_decade_control (Comma_Decade p z))"
    using checked by (auto simp: comma_crt_summary_region_checked_def comma_crt_summary_slice_checked_def)
  have cross_closed:
    "\<And>c z w. comma_summary_clock_admitted c \<Longrightarrow>
      z \<in> set comma_offset_representatives \<Longrightarrow>
      region c z \<Longrightarrow> control c z = Comma_Summary_Cross w \<Longrightarrow>
      region (comma_summary_clock_next c) w"
    using checked by (auto simp: comma_crt_summary_region_checked_def comma_crt_summary_slice_checked_def)
  have orbit:
    "comma_decade_control (Comma_Decade r x) =
      comma_decade_control (Comma_Decade r ?y)"
    by (rule comma_decade_control_orbit_representative[OF offset_bound])
  have source_control:
    "comma_decade_control (Comma_Decade r ?y) =
      Comma_Decade_Continue (Comma_Decade r' x')"
    using orbit continued state target by simp
  have physical_control:
    "comma_project_summary_control (comma_decade_control (Comma_Decade r ?y)) =
      Comma_Summary_Cross (comma_offset_representative x')"
    using source_control by simp
  have control_ok:
    "control (comma_summary_clock_of r) ?y =
      comma_project_summary_control (comma_decade_control (Comma_Decade r ?y))"
    by (rule control_on_region[OF phase_bound representative canonical_region])
  have selected:
    "control (comma_summary_clock_of r) ?y =
      Comma_Summary_Cross (comma_offset_representative x')"
    using control_ok physical_control by simp
  have target_region:
    "region (comma_summary_clock_next (comma_summary_clock_of r))
      (comma_offset_representative x')"
    by (rule cross_closed[OF comma_summary_clock_of_admitted representative
      canonical_region selected])
  have helix: "r' = (r + 1) mod 924" "x' \<le> 90"
    using comma_decade_continue_helix[OF admitted] continued state target by blast+
  have next_phase_bound: "r' < 924" using helix(1) by simp
  have next_clock: "comma_summary_clock_next (comma_summary_clock_of r) =
      comma_summary_clock_of r'"
    using helix(1) by (simp add: comma_summary_clock_next_exact)
  show ?thesis
    using target_region helix(2) next_phase_bound next_clock target
    by (simp add: comma_crt_summary_state_region_def comma_decade_admitted.simps)
qed

theorem comma_crt_graph_recurrence_on_region:
  assumes checked: "comma_crt_summary_region_checked region control summary"
    and source: "comma_crt_summary_state_region region s"
  shows "comma_decade_summary_step (comma_graph_summary_height summary)
    (comma_graph_summary_terminal summary) s"
proof -
  have admitted: "comma_decade_admitted s"
    using source by (simp add: comma_crt_summary_state_region_def split: comma_decade_state.splits)
  have in_region: "comma_summary_graph_state_region region s"
    using source by (simp add: comma_crt_summary_state_region_def
      comma_summary_graph_state_region_def split: comma_decade_state.splits)
  have control:
    "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
      region (comma_summary_clock_of r) x \<Longrightarrow>
      control (comma_summary_clock_of r) x =
        comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    using checked by (auto simp: comma_crt_summary_region_checked_def comma_crt_summary_slice_checked_def)
  have recurrence:
    "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
      x \<in> set comma_offset_representatives \<Longrightarrow>
      region c x \<Longrightarrow> comma_summary_graph_step control summary c x"
    using checked by (auto simp: comma_crt_summary_region_checked_def comma_crt_summary_slice_checked_def)
  show ?thesis by (rule comma_summary_graph_recurrence_on_region
    [OF control recurrence in_region admitted])
qed

theorem comma_crt_graph_exact_summary_on_region:
  assumes checked: "comma_crt_summary_region_checked region control summary"
    and source: "comma_crt_summary_state_region region s"
  shows "comma_decade_exact_summary s
    (comma_graph_summary_height summary s) (comma_graph_summary_terminal summary s)"
proof (rule comma_decade_summary_recurrence_sound_on_region
    [where region="comma_crt_summary_state_region region"])
  show "\<And>q. comma_crt_summary_state_region region q \<Longrightarrow>
      comma_decade_admitted q"
    by (auto simp: comma_crt_summary_state_region_def split: comma_decade_state.splits)
  show "\<And>q t. comma_crt_summary_state_region region q \<Longrightarrow>
      comma_decade_control q = Comma_Decade_Continue t \<Longrightarrow>
      comma_crt_summary_state_region region t"
    by (rule comma_crt_summary_region_continue_closed[OF checked])
  show "\<And>q. comma_decade_admitted q \<Longrightarrow>
      comma_crt_summary_state_region region q \<Longrightarrow>
      comma_decade_summary_step (comma_graph_summary_height summary)
        (comma_graph_summary_terminal summary) q"
    by (rule comma_crt_graph_recurrence_on_region[OF checked])
  show "comma_crt_summary_state_region region s" by (rule source)
qed

lemma comma_crt_source_crossing_summary:
  assumes valid: "comma_boundary_valid q"
    and issued: "comma_summary_chart_control (snd (snd q)) (comma_finite_initial q) =
      Comma_Round_Cross (Comma_Entry 1 d x)"
    and admitted: "comma_decade_admitted (Comma_Decade ((snd (snd q)+d) mod 924) x)"
    and summary: "comma_decade_exact_summary
      (Comma_Decade ((snd (snd q)+d) mod 924) x) height terminal"
  shows "comma_boundary_summary_semantics q (comma_summary_outcome (height+d) terminal)"
proof -
  have resumed: "comma_semantic_resume (snd (snd q))
      (Comma_Round_Cross (Comma_Entry 1 d x)) (comma_summary_outcome (height+d) terminal)"
    using admitted summary by auto
  have "comma_semantic_round_outcome (snd (snd q)) (comma_finite_initial q)
      (comma_summary_outcome (height+d) terminal)"
    unfolding comma_semantic_round_outcome_def using resumed issued
    by (simp only: comma_summary_chart_control_refines)
  then show ?thesis using valid by (simp add: comma_boundary_summary_semantics_iff)
qed

theorem comma_crt_graph_semantic_summary_checked:
  assumes control:
      "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
        control (comma_summary_clock_of r) x =
          comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and recurrence:
      "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
        x \<in> set comma_offset_representatives \<Longrightarrow>
        comma_summary_graph_step control summary c x"
  shows "comma_semantic_summary_checked (comma_graph_summary_height summary)
    (comma_graph_summary_terminal summary)"
  unfolding comma_semantic_summary_checked_def
  using comma_summary_graph_recurrence[OF control recurrence] by blast

theorem comma_crt_graph_exact_summary:
  assumes control:
      "\<And>r x. r < 924 \<Longrightarrow> x \<in> set comma_offset_representatives \<Longrightarrow>
        control (comma_summary_clock_of r) x =
          comma_project_summary_control (comma_decade_control (Comma_Decade r x))"
    and recurrence:
      "\<And>c x. comma_summary_clock_admitted c \<Longrightarrow>
        x \<in> set comma_offset_representatives \<Longrightarrow>
        comma_summary_graph_step control summary c x"
    and admitted: "comma_decade_admitted s"
  shows "comma_decade_exact_summary s (comma_graph_summary_height summary s)
    (comma_graph_summary_terminal summary s)"
  by (rule comma_summary_graph_exact[OF control recurrence admitted])

ML \<open>
  val checked = @{thms comma_crt_summary_slice_from_slices comma_crt_summary_region_from_slices
    comma_crt_summary_region_continue_closed
    comma_crt_graph_recurrence_on_region comma_crt_graph_exact_summary_on_region
    comma_crt_source_crossing_summary comma_crt_graph_semantic_summary_checked
    comma_crt_graph_exact_summary};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "CRT semantic summary fuel and legacy dependencies"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths)
    checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked)
    then () else error "CRT region summary proof depends on an oracle or skipped proof";
\<close>

end
