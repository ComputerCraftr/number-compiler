theory Comma_Guarded_Boundary_Action
  imports Comma_CRT_Boundary_Action.Comma_CRT_Boundary_Action
    Comma_Symbolic_Boundary_Round_Guards.Comma_Symbolic_Boundary_Round_Guards
begin

unbundle bit_operations_syntax

text \<open>A selected full-support source row provides the exact physical
initial event.  The resumed full summary is a separate checked premise.\<close>

theorem comma_guarded_boundary_action_sound:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and binding: "comma_semantic_port_program_of_source (comma_finite_initial q) = Some program"
    and phase: "snd (snd q) = p mod 924"
    and member: "(support,event) \<in> set (comma_guarded_round_rows program 0 (mask 924))"
    and active: "bit support (snd (snd q))"
    and checked: "comma_semantic_summary_checked height terminal"
    and resumed: "comma_decade_summary_resume height terminal (snd (snd q)) event = Some outcome"
  shows "comma_semantic_macro_defined q"
    and "comma_semantic_total_macro q = outcome"
    and "comma_semantic_total_children q = (case outcome of
      Comma_Landmine_At d \<Rightarrow> []
    | Comma_Fork_At a d \<Rightarrow>
        [(Comma_N,a,(snd (snd q)+d) mod 924),
         (Comma_Z,a,(snd (snd q)+d) mod 924)])"
proof -
  have selected: "\<exists>support. (support,event) \<in> set (comma_guarded_round_rows program 0 (mask 924))
      \<and> bit support (snd (snd q))"
    using member active by blast
  obtain existing where canonical: "comma_canonical_position_admitted (comma_finite_initial q)"
    and "comma_semantic_port_program_of_source (comma_finite_initial q) = Some existing"
    using comma_boundary_source_program[OF valid] by blast
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    by (rule comma_canonical_position_implies_round_admitted[OF canonical])
  have "event = snd (snd (comma_symbolic_round_receipt p (comma_finite_initial q)))"
    by (rule iffD1[OF comma_boundary_guarded_round_exact[OF valid binding phase] selected])
  also have "... = comma_decisive_endpoint_round (p mod 924) (comma_finite_initial q)"
    by (rule comma_symbolic_round_receipt_control)
  also have "... = comma_summary_chart_control (snd (snd q)) (comma_finite_initial q)"
    by (simp only: phase comma_summary_chart_control_refines
      comma_decisive_endpoint_round_refines_close[OF admitted])
  finally have control: "comma_summary_chart_control (snd (snd q)) (comma_finite_initial q) = event"
    by (rule sym)
  show "comma_semantic_macro_defined q"
    by (rule comma_boundary_chart_action_sound(1)[OF valid checked control resumed])
  show "comma_semantic_total_macro q = outcome"
    by (rule comma_boundary_chart_action_sound(2)[OF valid checked control resumed])
  show "comma_semantic_total_children q = (case outcome of
      Comma_Landmine_At d \<Rightarrow> []
    | Comma_Fork_At a d \<Rightarrow>
        [(Comma_N,a,(snd (snd q)+d) mod 924),
         (Comma_Z,a,(snd (snd q)+d) mod 924)])"
    by (rule comma_boundary_chart_action_sound(3)[OF valid checked control resumed])
qed

ML \<open>
  val actions = @{thms comma_guarded_boundary_action_sound comma_boundary_guarded_crossing};
  val _ = if null (Thm_Deps.all_oracles actions) then ()
    else error "Guarded boundary action depends on an oracle";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Guarded boundary action" (Comma_Proof_Dependency_Audit.fuel_forest_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) actions;
\<close>

end
