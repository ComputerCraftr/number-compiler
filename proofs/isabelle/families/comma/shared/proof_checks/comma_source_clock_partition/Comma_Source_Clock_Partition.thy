theory Comma_Source_Clock_Partition
  imports Comma_Symbolic_Near_Source.Comma_Source_Class_Step Complex_Main
begin

unbundle bit_operations_syntax

fun comma_guard_program_period :: "comma_semantic_port_program \<Rightarrow> nat" where
  "comma_guard_program_period (Comma_Entry_Core_Program f d r core) =
    comma_core_period (comma_phase_core_modulus core)"
| "comma_guard_program_period (Comma_Near_Residual_Program f d r) = 1"
| "comma_guard_program_period (Comma_Near_Boundary_Program f) = 1"

lemma comma_guard_program_clock:
  "0 < comma_guard_program_period program"
  "comma_guard_program_period program dvd 924"
  by (cases program; simp add: comma_core_period_def split: if_splits)+

lemma comma_guard_select_local_port:
  "comma_phase_program_step_at program phase shift =
    comma_phase_program_step_at program (phase mod comma_guard_program_period program) shift"
proof -
  let ?T = "comma_guard_program_period program"
  have reduced: "(phase+shift) mod 924 mod ?T = (phase mod ?T+shift) mod 924 mod ?T"
    by (simp add: mod_mod_cancel[OF comma_guard_program_clock(2)] mod_add_left_eq)
  have "comma_phase_program_selector_phase program ((phase+shift) mod 924) =
    comma_phase_program_selector_phase program ((phase mod ?T+shift) mod 924)"
    using reduced by (cases program) simp_all
  then show ?thesis
    by (simp only: comma_phase_program_step_at_selected)
qed

definition comma_guard_residue :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_guard_residue period slot =
    fold (\<lambda>j. set_bit (slot+j*period)) [0..<924 div period] 0"

lemma comma_guard_fold_bits:
  "bit (fold (\<lambda>j. set_bit (slot+j*period)) slots initial) phase =
    (bit (initial::nat) phase \<or> (\<exists>j\<in>set slots. phase=slot+j*period))"
  by (induction slots arbitrary: initial) (auto simp: bit_set_bit_iff)

lemma comma_guard_residue_bit:
  assumes period: "0<period" "period dvd 924"
    and phase: "phase<924" and slot: "slot<period"
  shows "bit (comma_guard_residue period slot) phase = (phase mod period=slot)"
proof -
  let ?q = "phase div period"
  have width: "924 div period * period = 924"
    using period(2) by (simp add: dvd_div_mult_self)
  have q: "?q < 924 div period"
  proof (rule ccontr)
    assume "\<not> ?q < 924 div period"
    then have "924 div period * period \<le> ?q * period"
      by (simp add: mult_right_mono)
    moreover have "?q * period \<le> phase" using div_mult_mod_eq[of phase period] by arith
    ultimately show False using width phase by arith
  qed
  have eq: "phase = (phase mod period) + ?q * period"
    using div_mult_mod_eq[of phase period] by arith

  have detect: "bit (comma_guard_residue period slot) phase =
    (\<exists>j\<in>set [0..<924 div period]. phase=slot+j*period)"
    by (simp add: comma_guard_residue_def comma_guard_fold_bits)
  show ?thesis
  proof
    assume "bit (comma_guard_residue period slot) phase"
    then obtain j where equality: "phase=slot+j*period" using detect by blast
    show "phase mod period=slot"
      using equality slot by simp
  next
    assume congruent: "phase mod period=slot"
    have in_range: "?q\<in>set [0..<924 div period]" using q by auto
    have exact: "phase=slot+?q*period" using eq congruent by arith
    have witness: "\<exists>j\<in>set [0..<924 div period]. phase=slot+j*period"
      by (rule bexI[where x="?q"]) (rule exact, rule in_range)
    show "bit (comma_guard_residue period slot) phase" using detect witness by simp
  qed
qed


lemma comma_guard_fold_sum:
  assumes pos: "period>0"
  shows "fold (\<lambda>j. set_bit (slot+j*period)) [0..<n] (0::nat) =
         (\<Sum>j<n. 2^(slot+j*period))"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  let ?p = "slot+n*period"
  let ?m = "fold (\<lambda>j. set_bit (slot+j*period)) [0..<n] (0::nat)"
  have fresh: "\<not> bit ?m ?p"
  proof
    assume "bit ?m ?p"
    then obtain j where j: "j<n" and eq: "slot+n*period=slot+j*period"
      by (auto simp: comma_guard_fold_bits)
    have "j*period<n*period"
      by (rule mult_strict_right_mono[OF j pos])
    with eq show False by simp
  qed
  have "fold (\<lambda>j. set_bit (slot+j*period)) [0..<Suc n] 0 = set_bit ?p ?m"
    by (simp add: upt_Suc_append)
  also have "\<dots> = ?m + 2^?p" using fresh by (simp add: set_bit_eq)
  also have "\<dots> = (\<Sum>j<Suc n. 2^(slot+j*period))" using Suc.IH by simp
  finally show ?case .
qed

lemma comma_guard_residue_geometric:
  "comma_guard_residue period slot =
    (if period=0 then 0
     else push_bit slot (mask (924 div period * period) div mask period))"
proof (cases "period=0")
  case True
  then show ?thesis by (simp add: comma_guard_residue_def)
next
  case False
  then have pos: "period>0" by simp
  let ?n = "924 div period"
  let ?a = "(2::nat)^period"
  have large: "?a>1" by (rule one_less_power[OF _ pos]) simp
  have monomial: "((2::nat)^j)^period = ?a^j" for j
  proof -
    have "((2::nat)^j)^period = 2^(j*period)" by (rule power_mult[symmetric])
    also have "\<dots> = 2^(period*j)" by (simp only: mult.commute)
    also have "\<dots> = ?a^j" by (rule power_mult)
    finally show ?thesis .
  qed
  have numerator: "?a^?n = 2^(?n*period)"
  proof -
    have "?a^?n = (2^?n)^period" by (rule monomial[symmetric])
    also have "\<dots> = 2^(?n*period)" by (rule power_mult[symmetric])
    finally show ?thesis .
  qed
  have "comma_guard_residue period slot = (\<Sum>j<?n. 2^(slot+j*period))"
    by (simp add: comma_guard_residue_def comma_guard_fold_sum[OF pos])
  also have "\<dots> = 2^slot * (\<Sum>j<?n. ?a^j)"
    by (simp only: power_add power_mult sum_distrib_left monomial)
  also have "\<dots> = push_bit slot (mask (?n*period) div mask period)"
    by (simp only: geometric_sum_nat[OF large] mask_eq_exp_minus_1 push_bit_eq_mult
        numerator mult.commute)
  finally show ?thesis using False by simp
qed

declare comma_guard_residue_def [code drop]
declare comma_guard_residue_geometric [code]



text \<open>For one authenticated local clock, the support intersection selects
exactly one slot at every supported receiving phase. This is a partition, not
a claim about terminals, children, first-hit height, or release admission.\<close>

lemma comma_source_clock_partition:
  assumes clock: "0 < period" "period dvd 924" and phase: "phase < 924"
  shows "bit support phase \<Longrightarrow> \<exists>!slot. slot < period \<and>
    bit (support AND comma_guard_residue period slot) phase"
proof -
  assume active: "bit support phase"
  have bound: "phase mod period < period" using clock by simp
  have select: "bit (support AND comma_guard_residue period (phase mod period)) phase"
    using active comma_guard_residue_bit[OF clock phase bound] by (simp add: bit_and_iff)
  have unique: "slot = phase mod period" if slot: "slot < period"
      and member: "bit (support AND comma_guard_residue period slot) phase" for slot
    using member comma_guard_residue_bit[OF clock phase slot] by (simp add: bit_and_iff)
  show ?thesis using bound select unique by blast
qed

lemma comma_source_clock_inactive:
  assumes "\<not> bit support phase"
  shows "\<not> bit (support AND comma_guard_residue period slot) phase"
  using assms by (simp add: bit_and_iff)

lemma comma_source_clock_selected_step:
  assumes phase: "phase < 924" and active: "bit support phase"
  shows "\<exists>!slot. slot < comma_guard_program_period program \<and>
    bit (support AND comma_guard_residue (comma_guard_program_period program) slot) phase \<and>
    comma_phase_program_step_at program phase shift =
      comma_phase_program_step_at program slot shift"
proof -
  let ?T = "comma_guard_program_period program"
  have unique: "\<exists>!slot. slot < ?T \<and> bit (support AND comma_guard_residue ?T slot) phase"
    by (rule comma_source_clock_partition[OF comma_guard_program_clock phase active])
  have exact: "comma_phase_program_step_at program phase shift =
      comma_phase_program_step_at program slot shift"
    if slot: "slot < ?T" and member: "bit (support AND comma_guard_residue ?T slot) phase" for slot
  proof -
    have "phase mod ?T = slot"
      using member comma_guard_residue_bit[OF comma_guard_program_clock phase slot] by (simp add: bit_and_iff)
    then show ?thesis using comma_guard_select_local_port[of program phase shift] by simp
  qed
  show ?thesis using unique exact by blast
qed

ML \<open>
  val checked = @{thms comma_guard_residue_bit comma_guard_residue_geometric comma_source_clock_partition
    comma_source_clock_inactive comma_source_clock_selected_step};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "unexpected oracle in source clock partition";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "skipped source clock partition" else ();
\<close>
end
