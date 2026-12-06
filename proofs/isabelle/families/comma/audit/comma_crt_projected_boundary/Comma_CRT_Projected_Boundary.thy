theory Comma_CRT_Projected_Boundary
  imports Comma_CRT_Boundary_Action.Comma_CRT_Boundary_Action
    Comma_CRT_Guarded_Laws.Comma_CRT_Guarded_Laws
    Comma_Decade_Orbit.Comma_Endpoint_Orbit_Interface
begin

text \<open>The canonical offset is sufficient to resume a boundary summary
once the initial source result is checked to be a zero-delta stop or an
exact one-decade crossing. The writer retains the physical source result.\<close>

fun comma_crt_boundary_summary ::
    "(comma_summary_clock \<Rightarrow> nat \<Rightarrow> nat \<times> comma_decade_terminal) \<Rightarrow>
      comma_summary_clock \<Rightarrow> comma_summary_control \<Rightarrow>
      (nat \<times> comma_decade_terminal) option" where
  "comma_crt_boundary_summary summary clock (Comma_Summary_Stop terminal) = Some (0,terminal)"
| "comma_crt_boundary_summary summary clock (Comma_Summary_Cross offset) =
    (let (height,terminal) = summary (comma_summary_clock_next clock) offset
     in Some (Suc height,terminal))"
| "comma_crt_boundary_summary summary clock Comma_Summary_Invalid = None"

lemma comma_crt_boundary_summary_resume:
  assumes shape: "comma_sector_base_admitted event"
  shows "map_option (case_prod comma_summary_outcome)
      (comma_crt_boundary_summary summary (comma_summary_clock_of phase)
        (comma_crt_chart_projection phase event)) =
    comma_decade_summary_resume (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary) phase event"
proof (cases event)
  case (Comma_Round_Cross target)
  then obtain x where target: "target=Comma_Entry 1 1 x" "x\<le>90"
    using shape by (cases target) (auto simp: comma_decade_root_admitted_def)
  have same_clock: "comma_summary_clock_next (comma_summary_clock_of phase) =
      comma_summary_clock_of ((phase+1) mod 924)"
    by (rule comma_summary_clock_next_exact)
  show ?thesis using Comma_Round_Cross target
    by (simp add: comma_crt_chart_projection_def same_clock comma_graph_summary_height_def
      comma_graph_summary_terminal_def Let_def split: prod.splits)
qed (use shape in \<open>simp_all add: comma_crt_chart_projection_def\<close>)

lemma comma_crt_boundary_chart_base_admitted:
  assumes valid: "comma_boundary_valid q"
  shows "comma_sector_base_admitted
    (comma_summary_chart_control (snd (snd q)) (comma_finite_initial q))"
proof -
  let ?source = "comma_finite_initial q"
  let ?phase = "snd (snd q)"
  obtain kind a r where q: "q = (kind,a,r)" by (cases q) auto
  have a: "2 \<le> a" "a \<le> 9" using valid by (simp_all add: q comma_boundary_valid_def)
  have canonical: "comma_canonical_position_admitted ?source"
    using a by (cases kind)
      (auto simp: q comma_finite_initial_def comma_canonical_position_admitted_def
        comma_sector_entry_bound_def)
  have admitted: "comma_round_admitted ?source"
    by (rule comma_canonical_position_implies_round_admitted[OF canonical])
  have zero: "comma_round_delta ?source = 0"
    by (cases kind) (simp_all add: q comma_finite_initial_def)
  obtain count position event where close: "comma_round_close ?phase ?source = (count,position,event)"
    by (cases "comma_round_close ?phase ?source") auto
  have chart: "comma_summary_chart_control ?phase ?source = event"
    by (simp only: comma_summary_chart_control_refines close snd_conv)
  have position_zero: "comma_round_delta position = 0"
    by (simp only: comma_round_close_delta[OF close admitted] zero)
  note trace = comma_round_close_refines_trace[OF close]
  have event_admitted: "comma_sector_base_admitted event"
  proof (cases event)
    case (Comma_Round_Cross target)
    have crossed: "comma_round_close ?phase ?source = (count,position,Comma_Round_Cross target)"
      using close Comma_Round_Cross by simp
    obtain x where "target=Comma_Entry 1 1 x" "x\<le>90"
      using comma_round_close_crossing_phase[OF crossed admitted] zero by auto
    then show ?thesis using Comma_Round_Cross
      by (simp add: comma_decade_root_admitted_def)
  next
    case (Comma_Round_Fork digit delta)
    have step: "comma_finite_step (?phase mod 924) position = Comma_Fork digit delta"
      using trace Comma_Round_Fork by simp
    have "delta=0" using step position_zero
      by (cases position) (auto simp: comma_finite_step_def comma_weighted_step_def Let_def
        split: if_splits)
    then show ?thesis using Comma_Round_Fork by simp
  next
    case (Comma_Round_Landmine delta)
    have step: "comma_finite_step (?phase mod 924) position = Comma_Landmine delta"
      using trace Comma_Round_Landmine by simp
    have "delta=0" using step position_zero
      by (cases position) (auto simp: comma_finite_step_def comma_weighted_step_def Let_def
        split: if_splits)
    then show ?thesis using Comma_Round_Landmine by simp
  next
    case Comma_Round_Invalid
    then show ?thesis using comma_round_close_admitted(2)[OF close admitted] by contradiction
  qed
  show ?thesis using event_admitted by (simp only: chart)
qed

lemma comma_crt_projected_boundary_action:
  assumes valid: "comma_boundary_valid q"
    and checked: "comma_semantic_summary_checked (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary)"
    and projected: "comma_crt_chart_projection (snd (snd q))
      (comma_summary_chart_control (snd (snd q)) (comma_finite_initial q)) = control"
    and readout: "comma_crt_boundary_summary summary (comma_summary_clock_of (snd (snd q))) control =
      Some (height,terminal)"
  shows "comma_semantic_macro_defined q"
    and "comma_semantic_total_macro q = comma_summary_outcome height terminal"
proof -
  let ?event = "comma_summary_chart_control (snd (snd q)) (comma_finite_initial q)"
  have shape: "comma_sector_base_admitted ?event"
    by (rule comma_crt_boundary_chart_base_admitted[OF valid])
  have resume: "comma_decade_summary_resume (comma_graph_summary_height summary)
      (comma_graph_summary_terminal summary) (snd (snd q)) ?event =
        Some (comma_summary_outcome height terminal)"
    using comma_crt_boundary_summary_resume[OF shape, of summary "snd (snd q)"]
    by (simp only: projected readout option.map prod.case)
  show "comma_semantic_macro_defined q"
    by (rule comma_boundary_chart_action_sound(1)[OF valid checked refl resume])
  show "comma_semantic_total_macro q = comma_summary_outcome height terminal"
    by (rule comma_boundary_chart_action_sound(2)[OF valid checked refl resume])
qed

ML \<open>
  val checked = @{thms comma_crt_boundary_summary_resume comma_crt_boundary_chart_base_admitted
    comma_crt_projected_boundary_action};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "projected boundary scope" (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Projected boundary action depends on an oracle or skipped proof";
\<close>

end
