theory Comma_Entry_Source
  imports Comma_Entry_Core_Source
begin

definition comma_semantic_b1_entry_near_terminal ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_semantic_b1_entry_near_terminal f entry_x slot =
    snd (comma_near_closed_germ f
      (comma_finite_headroom f slot 0 entry_x))"

definition comma_semantic_b1_entry_near_port_action ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
      comma_source_continuation_action" where
  "comma_semantic_b1_entry_near_port_action f entry_x slot =
    comma_semantic_b1_near_control_port_action f 0
      (comma_semantic_b1_entry_near_terminal f entry_x slot)"

lemma comma_semantic_b1_entry_slot_decisive_near:
  fixes f entry_x slot :: nat
  assumes admitted: "comma_round_admitted (Comma_Entry f 0 entry_x)"
    and slot: "slot < comma_decisive_sector_period (Comma_Entry f 0 entry_x)"
  shows "comma_decisive_sector_target slot (Comma_Entry f 0 entry_x) =
    Comma_Near f 0 (comma_semantic_b1_entry_near_terminal f entry_x slot)"
proof -
  have sector: "1 \<le> f" "f \<le> 9" and source_bound: "entry_x \<le> 98"
    using admitted by simp_all
  have period_divides: "comma_decisive_sector_period (Comma_Entry f 0 entry_x) dvd 924"
    by (rule comma_decisive_sector_period_admitted(2)[OF admitted])
  have period_le: "comma_decisive_sector_period (Comma_Entry f 0 entry_x) \<le> 924"
    using dvd_imp_le[OF period_divides] by simp
  have slot_lt: "slot < 924" using slot period_le by arith
  have positive: "comma_finite_period f (entry_x mod 10) \<noteq> 0"
    using comma_finite_period_in_catalog[rule_format, of f "entry_x mod 10"] sector
    by (auto simp: comma_cycle_displacements_def)
  have step: "comma_fast_step (slot mod 924) (Comma_Entry f 0 entry_x) =
      Comma_Next (Comma_Near f 0 (comma_finite_headroom f (slot mod 924) 0 entry_x))"
    using sector source_bound positive
    by (simp add: comma_fast_step_correct comma_finite_step_def
      comma_weighted_step_def Let_def)
  have target: "comma_decisive_sector_target slot (Comma_Entry f 0 entry_x) =
      comma_fast_sector_target slot (Comma_Entry f 0 entry_x)"
    by (rule comma_decisive_sector_target_refines_fast[OF admitted])
  show ?thesis using target step slot_lt
    by (simp add: comma_fast_sector_target.simps comma_semantic_b1_entry_near_terminal_def)
qed

lemma comma_semantic_b1_entry_slot_action_near:
  fixes f entry_x slot :: nat
  assumes admitted: "comma_round_admitted (Comma_Entry f 0 entry_x)"
    and slot: "slot < comma_decisive_sector_period (Comma_Entry f 0 entry_x)"
  shows "comma_semantic_b1_source_port_action (Comma_Entry f 0 entry_x) slot =
    comma_semantic_b1_entry_near_port_action f entry_x slot"
  using comma_semantic_b1_entry_slot_decisive_near[OF admitted slot]
  by (simp add: comma_semantic_b1_source_port_action_def
      comma_semantic_b1_entry_near_port_action_def
      comma_source_continuation_base.simps)

lemma comma_semantic_b1_entry_source_ports_near:
  fixes f entry_x :: nat
  assumes admitted: "comma_round_admitted (Comma_Entry f 0 entry_x)"
  shows "comma_semantic_b1_source_port_actions (Comma_Entry f 0 entry_x) =
    map (comma_semantic_b1_entry_near_port_action f entry_x)
      [0..<comma_decisive_sector_period (Comma_Entry f 0 entry_x)]"
proof -
  let ?period = "comma_decisive_sector_period (Comma_Entry f 0 entry_x)"
  have pointwise:
    "\<And>slot. slot \<in> set [0..<?period] \<Longrightarrow>
      comma_semantic_b1_source_port_action (Comma_Entry f 0 entry_x) slot =
        comma_semantic_b1_entry_near_port_action f entry_x slot"
  proof -
    fix slot
    assume slot: "slot \<in> set [0..<?period]"
    have bound: "slot < ?period" using slot by simp
    show "comma_semantic_b1_source_port_action (Comma_Entry f 0 entry_x) slot =
        comma_semantic_b1_entry_near_port_action f entry_x slot"
      by (rule comma_semantic_b1_entry_slot_action_near[OF admitted bound])
  qed
  show ?thesis
    unfolding comma_semantic_b1_source_port_actions_def
      comma_source_continuation_base.simps
    by (rule map_cong[OF refl]) (rule pointwise)
qed

lemma comma_semantic_b1_source_action_at_port:
  fixes source :: comma_finite_position and phase :: nat
  assumes admitted: "comma_round_admitted source"
    and phase: "phase < comma_decisive_sector_period
      (comma_source_continuation_base source)"
  shows "comma_source_continuation_action_at source phase =
    comma_semantic_b1_source_port_action source phase"
proof -
  let ?period = "comma_decisive_sector_period
    (comma_source_continuation_base source)"
  have positive: "0 < ?period"
    by (rule comma_decisive_sector_period_admitted(1)
      [OF comma_source_continuation_base_admitted[OF admitted]])
  have ports:
    "comma_source_continuation_id source =
      (?period, comma_semantic_b1_source_port_actions source)"
    by (rule comma_semantic_b1_source_id_ports[OF admitted])
  show ?thesis using ports phase positive
    by (simp add: comma_source_continuation_action_at_def
        comma_semantic_b1_source_port_actions_def)
qed

text \<open>
Offsets that agree modulo the checked finite period at a fixed leading
sector have the same complete local control-port row.  This is a genuine
pre-evaluation transport law: its assumptions are scalar source coordinates,
not an already constructed action list or graph-validity fact.  It does not
identify physical elapsed time or weighted carry.
\<close>

lemma comma_semantic_b1_entry_headroom_modular_rebase:
  fixes f x y slot :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and digit: "x mod 10 = y mod 10"
    and residue:
      "x mod (comma_finite_period_fast f (x mod 10)) =
       y mod (comma_finite_period_fast f (x mod 10))"
  shows "comma_finite_headroom f slot 0 x =
    comma_finite_headroom f slot 0 y"
proof -
  let ?P = "comma_finite_period f (x mod 10)"
  let ?power = "comma_power_residue ?P (slot mod 924)"
  let ?e = "comma_finite_guard_extra f"
  have dx: "x mod 10 < 10" by simp
  have dy: "y mod 10 < 10" by simp
  have fast_x: "comma_finite_period_fast f (x mod 10) = ?P"
    by (rule comma_finite_period_fast_correct[OF sector dx])
  have exact_period: "comma_finite_period f (y mod 10) = ?P"
    using digit by simp
  have residue_exact: "x mod ?P = y mod ?P"
    using residue by (simp only: fast_x)
  have int_residue: "int x mod int ?P = int y mod int ?P"
  proof -
    have cast: "int (x mod ?P) = int (y mod ?P)"
      by (rule arg_cong[where f="\<lambda>n::nat. int n", OF residue_exact])
    show ?thesis using cast
      by (simp only: of_nat_mod of_nat_numeral of_nat_0 of_nat_1)
  qed
  have remainder:
    "(int ?power - int x - int (1 + ?e)) mod int ?P =
     (int ?power - int y - int (1 + ?e)) mod int ?P"
  proof -
    have first:
      "(int ?power - int x) mod int ?P =
       (int ?power - int y) mod int ?P"
      by (rule mod_diff_cong[OF refl int_residue])
    show ?thesis by (rule mod_diff_cong[OF first refl])
  qed
  have left:
    "comma_finite_headroom f slot 0 x =
     1 + ?e + nat ((int ?power - int x - int (1 + ?e)) mod int ?P)"
    by (simp add: comma_finite_headroom_def Let_def)
  have right:
    "comma_finite_headroom f slot 0 y =
     1 + ?e + nat ((int ?power - int y - int (1 + ?e)) mod int ?P)"
    using exact_period
    by (simp add: comma_finite_headroom_def Let_def)
  show ?thesis using left right remainder by simp
qed

lemma comma_semantic_b1_entry_control_port_modular_rebase:
  fixes f x y slot :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and digit: "x mod 10 = y mod 10"
    and residue:
      "x mod (comma_finite_period_fast f (x mod 10)) =
       y mod (comma_finite_period_fast f (x mod 10))"
  shows "comma_semantic_b1_entry_near_port_action f x slot =
    comma_semantic_b1_entry_near_port_action f y slot"
  using comma_semantic_b1_entry_headroom_modular_rebase[OF sector digit residue]
  by (simp add: comma_semantic_b1_entry_near_port_action_def
      comma_semantic_b1_entry_near_terminal_def)

lemma comma_semantic_b1_entry_local_period_modular_rebase:
  fixes f x y :: nat
  assumes digit: "x mod 10 = y mod 10"
  shows "comma_decisive_sector_period (Comma_Entry f 0 x) =
    comma_decisive_sector_period (Comma_Entry f 0 y)"
  using digit by (simp add: comma_decisive_sector_period_def)

lemma comma_guarded_source_port_action_periodic:
  assumes admitted: "comma_round_admitted source"
    and normalized: "source=comma_source_continuation_base source"
  shows "comma_semantic_b1_source_port_action source slot =
    comma_semantic_b1_source_port_action source
      (slot mod comma_decisive_sector_period source)"
proof -
  let ?period = "comma_decisive_sector_period source"
  have same: "slot mod ?period = (slot mod ?period) mod ?period"
    by simp
  have target:
    "comma_decisive_sector_target slot source =
      comma_decisive_sector_target (slot mod ?period) source"
    by (rule comma_decisive_sector_target_period[OF admitted same])
  show ?thesis using target normalized
    by (simp add: comma_semantic_b1_source_port_action_def)
qed

lemma comma_guarded_source_action_at_port:
  assumes admitted: "comma_round_admitted source"
    and normalized: "source=comma_source_continuation_base source"
  shows "comma_source_continuation_action_at source phase =
    comma_semantic_b1_source_port_action source phase"
proof -
  let ?period = "comma_decisive_sector_period source"
  have positive: "0 < ?period"
    by (rule comma_decisive_sector_period_admitted(1)[OF admitted])
  have slot: "phase mod ?period < ?period" using positive by simp
  have exact_slot:
    "comma_source_continuation_action_at source (phase mod ?period) =
      comma_semantic_b1_source_port_action source (phase mod ?period)"
    using comma_semantic_b1_source_action_at_port[OF admitted, of
      "phase mod ?period"] normalized slot by simp
  have action_periodic:
    "comma_source_continuation_action_at source phase =
      comma_source_continuation_action_at source (phase mod ?period)"
    using normalized
    by (simp add: comma_source_continuation_action_at_def
        comma_source_continuation_id_def Let_def)
  have port_periodic:
    "comma_semantic_b1_source_port_action source phase =
      comma_semantic_b1_source_port_action source (phase mod ?period)"
    by (rule comma_guarded_source_port_action_periodic[OF admitted normalized])
  show ?thesis using exact_slot action_periodic port_periodic by simp
qed

lemma comma_semantic_b1_action_at_selected_port:
  assumes admitted: "comma_round_admitted source"
    and normalized: "source=comma_source_continuation_base source"
  shows "comma_source_continuation_action_at source phase =
    comma_semantic_b1_source_port_action source
      (phase mod comma_decisive_sector_period source)"
  by (rule trans[OF comma_guarded_source_action_at_port[OF admitted normalized]
    comma_guarded_source_port_action_periodic[OF admitted normalized]])


ML \<open>
  val checked = @{thms comma_semantic_b1_entry_slot_decisive_near
    comma_semantic_b1_entry_slot_action_near comma_semantic_b1_entry_control_port_modular_rebase
    comma_semantic_b1_action_at_selected_port};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Entry source oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "Entry source skipped proof" else ();
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Entry source excludes legacy authority"
    ["comma_round_close", "comma_finite_macro", "comma_terminal_weight_decode",
     "comma_phase_class_survival_lengths", "comma_python_first_terminal_walk"] checked;
\<close>


end
