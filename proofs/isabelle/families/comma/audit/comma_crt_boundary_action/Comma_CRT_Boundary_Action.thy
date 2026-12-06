theory Comma_CRT_Boundary_Action
  imports Comma_Semantic_Total_Macro.Comma_Semantic_Total_Macro
    Comma_CRT_Summary_Interface.Comma_CRT_Summary_Interface
begin

text \<open>The initial chart action is an ordered physical boundary action only
when its complete round result and the resumed summary are both checked.  The
projected Control label alone does not carry the elapsed exponent delta.\<close>

lemma comma_boundary_chart_action_sound:
  assumes valid: "comma_boundary_valid q"
    and checked: "comma_semantic_summary_checked height terminal"
    and source: "comma_summary_chart_control (snd (snd q)) (comma_finite_initial q) = event"
    and resumed: "comma_decade_summary_resume height terminal (snd (snd q)) event = Some outcome"
  shows "comma_semantic_macro_defined q"
    and "comma_semantic_total_macro q = outcome"
    and "comma_semantic_total_children q = (case outcome of
      Comma_Landmine_At d \<Rightarrow> []
    | Comma_Fork_At a d \<Rightarrow>
        [(Comma_N,a,(snd (snd q)+d) mod 924),
         (Comma_Z,a,(snd (snd q)+d) mod 924)])"
proof -
  have control: "snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q))) = event"
    using source by (simp only: comma_summary_chart_control_refines)
  have computed: "comma_semantic_total_boundary height terminal q = Some outcome"
    using valid resumed control by (simp add: comma_semantic_total_boundary_def)
  have semantic: "comma_boundary_summary_semantics q outcome"
    by (rule comma_semantic_total_boundary_refines[OF checked computed])
  show "comma_semantic_macro_defined q"
    using semantic by (auto simp: comma_semantic_macro_defined_def)
  have total: "comma_semantic_total_macro q = outcome"
    by (rule comma_semantic_total_macro_agrees[OF semantic])
  show "comma_semantic_total_macro q = outcome" by (rule total)
  show "comma_semantic_total_children q = (case outcome of
      Comma_Landmine_At d \<Rightarrow> []
    | Comma_Fork_At a d \<Rightarrow>
        [(Comma_N,a,(snd (snd q)+d) mod 924),
         (Comma_Z,a,(snd (snd q)+d) mod 924)])"
    by (simp only: comma_semantic_total_children_def total)
qed

ML \<open>
  val boundary_actions = @{thms comma_boundary_chart_action_sound};
  val _ = if null (Thm_Deps.all_oracles boundary_actions) then ()
    else error "CRT boundary action depends on an oracle";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "CRT boundary action" (Comma_Proof_Dependency_Audit.fuel_forest_paths @
      Comma_Proof_Dependency_Audit.structural_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) boundary_actions;
\<close>

end
