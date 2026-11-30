theory Comma_Normalized_Source_Round
  imports Comma_Symbolic_Source_Point_Trace.Comma_Symbolic_Source_Point_Trace
begin

text \<open>The admitted one-round action has an exact normalized outcome at
every phase. A cross produces a new decade entry, and a fork or landmine
occurs inside the input decade. This statement uses a single decisive round.\<close>

theorem comma_decisive_round_normalized:
  assumes admitted: "comma_round_admitted source"
    and normalized: "comma_round_delta source = 0"
  shows "(case comma_decisive_endpoint_round phase source of
    Comma_Round_Cross child \<Rightarrow> (\<exists>x\<le>90. child = Comma_Entry 1 1 x)
  | Comma_Round_Fork a delta \<Rightarrow> delta = 0 \<and> 2 \<le> a \<and> a \<le> 9
  | Comma_Round_Landmine delta \<Rightarrow> delta = 0
  | Comma_Round_Invalid \<Rightarrow> False)"
  using admitted normalized
proof (induction phase source rule: comma_decisive_endpoint_round.induct[case_names step])
  case (step phase source)
  note valid = step.prems(1)
  obtain target move where packet:
    "comma_decisive_endpoint_packet phase source = (target,move)"
    by (cases "comma_decisive_endpoint_packet phase source") auto
  have target: "target = comma_decisive_sector_target phase source"
    using packet by (simp add: comma_decisive_endpoint_packet_def Let_def)
  have target_admitted: "comma_round_admitted target"
    using comma_decisive_packet_target_admitted[OF valid, of phase] packet by simp
  have fast: "comma_fast_step (phase mod 924) target = move"
    using packet target by (simp add: comma_decisive_endpoint_packet_def Let_def)
  have action: "comma_finite_step (phase mod 924) target = move"
    using fast by (simp only: comma_fast_step_correct)
  have round: "comma_decisive_endpoint_round phase source =
    (case move of Comma_Next child \<Rightarrow>
      if comma_round_crossing target child then Comma_Round_Cross child
      else comma_decisive_endpoint_round phase child
    | Comma_Fork a delta \<Rightarrow> Comma_Round_Fork a delta
    | Comma_Landmine delta \<Rightarrow> Comma_Round_Landmine delta
    | Comma_Invalid \<Rightarrow> Comma_Round_Invalid)"
    using comma_decisive_endpoint_round_packet[OF valid, of phase] packet by simp
  have target_normalized: "comma_round_delta target = 0"
    using step.prems(2) target by (simp only: comma_decisive_sector_target_delta)
  show ?case
  proof (cases move)
    case (Comma_Next child)
    have child_action: "comma_finite_step (phase mod 924) target = Comma_Next child"
      using action Comma_Next by simp
    show ?thesis
    proof (cases "comma_round_crossing target child")
      case True
      have result: "comma_decisive_endpoint_round phase source = Comma_Round_Cross child"
        using round Comma_Next True by simp
      show ?thesis using comma_decisive_cross_shape[OF valid result] result step.prems(2) by simp
    next
      case False
      have child_admitted: "comma_round_admitted child"
        by (rule comma_round_next_admitted[OF target_admitted child_action])
      have child_normalized: "comma_round_delta child = 0"
        using comma_round_next_delta[OF target_admitted child_action] False target_normalized by simp
      show ?thesis using step.IH[OF valid target] fast Comma_Next False child_admitted child_normalized round
        by simp
    qed
  next
    case (Comma_Fork a delta)
    obtain f d h where near: "target = Comma_Near f d h"
      using comma_decisive_sector_target_near[OF valid, of phase] target by metis
    have f: "1 \<le> f" using target_admitted near by simp
    have facts: "delta = 0 \<and> 2 \<le> a \<and> a \<le> 9"
      using action near target_normalized Comma_Fork f
      by (auto simp: comma_near_control_formula Let_def split: if_splits)
    show ?thesis using round Comma_Fork facts by simp
  next
    case (Comma_Landmine delta)
    obtain f d h where near: "target = Comma_Near f d h"
      using comma_decisive_sector_target_near[OF valid, of phase] target by metis
    have "delta = 0" using action near target_normalized Comma_Landmine
      by (auto simp: comma_near_control_formula Let_def split: if_splits)
    then show ?thesis using round Comma_Landmine by simp
  next
    case Comma_Invalid
    then show ?thesis using action comma_round_admitted_not_invalid[OF target_admitted, of phase] by simp
  qed
qed

ML \<open>
  val checked = @{thms comma_decisive_round_normalized};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Normalized source round" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Normalized source round"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
