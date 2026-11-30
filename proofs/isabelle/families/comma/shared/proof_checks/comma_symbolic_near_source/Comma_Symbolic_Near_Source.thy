theory Comma_Symbolic_Near_Source
  imports Comma_Source_Guarded_Port Comma_Terminal_Event.Comma_Terminal_Event
begin

definition comma_near_parameterized_operator ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "comma_near_parameterized_operator f H = comma_near_closed_germ f H"

record comma_near_event_clock_result =
  near_clock_steps :: nat
  near_clock_residual :: nat
  near_clock_terminal :: comma_terminal_payload

definition comma_near_event_clock_bind ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
      comma_near_event_clock_result" where
  "comma_near_event_clock_bind p f delta H =
    (let clock = comma_near_parameterized_operator f H
     in \<lparr>near_clock_steps=fst clock, near_clock_residual=snd clock,
          near_clock_terminal=comma_terminal_event_germ (p mod 924) f delta
            (snd clock)\<rparr>)"

definition comma_near_event_clock_weight ::
    "comma_near_event_clock_result \<Rightarrow> nat" where
  "comma_near_event_clock_weight clock =
    near_clock_steps clock + terminal_units (near_clock_terminal clock)"

definition comma_near_symbolic_port_operator ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
      comma_source_continuation_action \<times> nat" where
  "comma_near_symbolic_port_operator f H slot =
    (comma_semantic_b1_near_control_port_action f 0
       (near_clock_residual (comma_near_event_clock_bind slot f 0 H)),
     near_clock_steps (comma_near_event_clock_bind slot f 0 H))"

declare comma_near_symbolic_port_operator_def [code drop]

lemma comma_near_symbolic_port_operator_eval [code]:
  "comma_near_symbolic_port_operator f H slot =
    (case comma_near_closed_germ f H of (n,t) \<Rightarrow>
      (comma_semantic_b1_near_control_port_action f 0 t,n))"
  by (cases "comma_near_closed_germ f H")
    (simp add: comma_near_symbolic_port_operator_def
      comma_near_event_clock_bind_def comma_near_parameterized_operator_def Let_def)

lemma comma_near_symbolic_port_operator_source:
  fixes f H slot :: nat
  shows "comma_near_symbolic_port_operator f H slot =
    (comma_semantic_b1_source_port_action (Comma_Near f 0 H) slot,
     fst (comma_near_closed_germ f H))"
  by (simp add: comma_near_symbolic_port_operator_def
      comma_near_event_clock_bind_def comma_near_parameterized_operator_def
      comma_semantic_b1_source_port_action_def
      comma_source_continuation_base.simps
      comma_decisive_sector_target.simps Let_def)

definition comma_near_residual_binding ::
    "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<times> (nat \<times> nat)" where
  "comma_near_residual_binding f H =
    (let g = (if f<9 then 1 else 0)+1;
         d = (10-H mod 10) mod 10;
         P = comma_finite_period_fast f d;
         B = H-g
     in ((d,B mod P),
         ((B div P)*comma_cycle_length_fast f,g+B mod P)))"

lemma comma_near_symbolic_port_operator_residual:
  assumes sector: "1\<le>f" "f\<le>9"
    and admitted: "1\<le>H" "H\<le>540"
    and interior: "(if f<9 then 1 else 0)<H"
  shows "let binding = comma_near_residual_binding f H;
             elapsed = fst (snd binding); reduced = snd (snd binding)
         in comma_near_symbolic_port_operator f H slot =
           (fst (comma_near_symbolic_port_operator f reduced slot),
            elapsed + snd (comma_near_symbolic_port_operator f reduced slot))"
proof -
  let ?binding = "comma_near_residual_binding f H"
  let ?reduced = "snd (snd ?binding)"
  let ?elapsed = "fst (snd ?binding)"
  have factor:
    "comma_near_closed_germ f H =
      (?elapsed + fst (comma_near_closed_germ f ?reduced),
       snd (comma_near_closed_germ f ?reduced))"
    using comma_near_closed_germ_residual_factorization[OF sector admitted interior]
    by (simp add: comma_near_residual_binding_def Let_def)
  obtain n t where reduced: "comma_near_closed_germ f ?reduced=(n,t)"
    by (cases "comma_near_closed_germ f ?reduced") auto
  have original: "comma_near_closed_germ f H=(?elapsed+n,t)"
    using factor reduced by simp
  show ?thesis
    by (simp add: Let_def comma_near_symbolic_port_operator_eval original reduced)
qed


ML \<open>
  val checked = @{thms comma_near_symbolic_port_operator_source
    comma_near_symbolic_port_operator_residual};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Near source oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Near source skipped proof" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Near source excludes legacy authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
