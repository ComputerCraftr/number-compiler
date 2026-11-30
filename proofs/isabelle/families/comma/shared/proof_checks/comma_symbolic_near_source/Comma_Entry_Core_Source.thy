theory Comma_Entry_Core_Source
  imports Comma_Source_Guarded_Port
begin

definition comma_c1_b1_entry_core_port_action ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> comma_source_continuation_action" where
  "comma_c1_b1_entry_core_port_action f entry_x slot =
    (let key = comma_decisive_entry_clock_key
        (comma_cyclotomic_clock_of (slot mod 924)) f entry_x
     in case comma_entry_port_refined_locator f (fst key) (snd key) of
       Some (active,residual,h) \<Rightarrow>
         comma_semantic_b1_near_control_port_action f 0 h
     | None \<Rightarrow> Comma_Continuation_Invalid)"

lemma comma_c1_b1_entry_core_port_action_period:
  fixes f offset r s T :: nat
  assumes sector: "1\<le>f" "f\<le>9"
    and period: "T=comma_core_period
      (comma_core_modulus (comma_finite_period_fast f (offset mod 10)))"
    and same: "r mod T=s mod T"
  shows "comma_c1_b1_entry_core_port_action f offset r =
    comma_c1_b1_entry_core_port_action f offset s"
proof -
  have key:
    "comma_decisive_entry_clock_key
        (comma_cyclotomic_clock_of (r mod 924)) f offset =
      comma_decisive_entry_clock_key
        (comma_cyclotomic_clock_of (s mod 924)) f offset"
    using comma_decisive_entry_clock_key_period
      [OF sector period same, where delta=0]
    by (simp only: add_0_right)
  show ?thesis
    by (simp only: comma_c1_b1_entry_core_port_action_def Let_def key)
qed

lemma comma_c1_b1_entry_core_port_action_source_exact:
  fixes f offset slot :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and offset: "offset \<le> 98"
  shows "comma_c1_b1_entry_core_port_action f offset slot =
    comma_semantic_b1_source_port_action (Comma_Entry f 0 offset) slot"
proof -
  have admitted: "comma_round_admitted (Comma_Entry f 0 offset)"
    using sector offset by simp
  have selected_exists:
    "\<exists>d eta active residual h.
      comma_decisive_entry_clock_key
        (comma_cyclotomic_clock_of (slot mod 924)) f offset = (d,eta) \<and>
      comma_entry_port_refined_locator f d eta = Some (active,residual,h) \<and>
      1 \<le> active \<and> active \<le> 9 \<and>
      residual < comma_port_dwell f active \<and>
      comma_fast_sector_target slot (Comma_Entry f 0 offset) =
        Comma_Near f 0 h"
    using comma_decisive_entry_core_clock_refines
      [OF sector(1) sector(2) offset, where r=slot and delta=0]
    by simp
  obtain d eta active residual h where selected:
    "comma_decisive_entry_clock_key
        (comma_cyclotomic_clock_of (slot mod 924)) f offset=(d,eta)"
    "comma_entry_port_refined_locator f d eta=Some (active,residual,h)"
    "1 \<le> active" "active \<le> 9"
    "residual < comma_port_dwell f active"
    "comma_fast_sector_target slot (Comma_Entry f 0 offset)=
      Comma_Near f 0 h"
    using selected_exists by blast
  show ?thesis
    using selected
    by (simp add: comma_c1_b1_entry_core_port_action_def
      comma_semantic_b1_source_port_action_def
      comma_decisive_sector_target.simps Let_def)
qed

lemma comma_c1_b1_entry_core_port_action_exact:
  fixes f offset slot :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and offset: "offset \<le> 98"
  shows "comma_c1_b1_entry_core_port_action f offset slot =
    comma_source_continuation_action_of_packet
      (comma_decisive_endpoint_packet slot (Comma_Entry f 0 offset))"
proof -
  have admitted: "comma_round_admitted (Comma_Entry f 0 offset)"
    using sector offset by simp
  have source_action:
    "comma_c1_b1_entry_core_port_action f offset slot =
      comma_semantic_b1_source_port_action (Comma_Entry f 0 offset) slot"
    by (rule comma_c1_b1_entry_core_port_action_source_exact[OF sector offset])
  have packet:
    "comma_semantic_b1_source_port_action (Comma_Entry f 0 offset) slot =
      comma_source_continuation_action_of_packet
        (comma_decisive_endpoint_packet slot (Comma_Entry f 0 offset))"
    using comma_semantic_b1_source_port_action_packet[OF admitted]
    by (simp add: comma_source_continuation_base.simps)
  show ?thesis using source_action packet by simp
qed


ML \<open>
  val checked = @{thms comma_c1_b1_entry_core_port_action_period
    comma_c1_b1_entry_core_port_action_source_exact comma_c1_b1_entry_core_port_action_exact};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Entry core source oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Entry core source skipped proof" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Entry core source excludes legacy authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>

end
