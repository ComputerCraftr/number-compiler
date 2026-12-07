theory Comma_Return_Induction
  imports Comma_Return_Path.Comma_Return_Path
    Comma_Decade_Helix.Comma_Decade_Helix
    Comma_Fast_Control.Comma_Fast_Control
begin

text \<open>A return carries its actual exponent displacement. Neither its
construction nor its repetition needs a global rank table. This proves legal
infinite continuation only; excluding smaller siblings is a separate theorem.
The nine-sector local bound is arithmetic, not a bound on future decades.\<close>

inductive comma_round_reaches ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_outcome \<Rightarrow> bool"
  for r where
  fork: "comma_fast_round_aux 9 r source=Comma_Round_Fork a d \<Longrightarrow>
    comma_round_reaches r source (Comma_Fork_At a d)"
| landmine: "comma_fast_round_aux 9 r source=Comma_Round_Landmine d \<Longrightarrow>
    comma_round_reaches r source (Comma_Landmine_At d)"
| crossing: "comma_fast_round_aux 9 r source=Comma_Round_Cross target \<Longrightarrow>
    comma_round_reaches r target outcome \<Longrightarrow> comma_round_reaches r source outcome"

text \<open>Occurrence delta is transported into the phase before evaluating a
complete boundary tail. The outcome shift is retained explicitly: a cached
canonical tail may be reused at another occurrence only after restoring its
exact fork or landmine offset. This is a transport theorem, not an equality of
the unshifted outcomes.\<close>

fun comma_return_shift_outcome :: "nat \<Rightarrow> comma_finite_outcome \<Rightarrow>
    comma_finite_outcome" where
  "comma_return_shift_outcome k (Comma_Fork_At a d)=Comma_Fork_At a (d+k)"
| "comma_return_shift_outcome k (Comma_Landmine_At d)=Comma_Landmine_At (d+k)"

lemma comma_return_shift_admitted:
  "comma_round_admitted source \<Longrightarrow>
    comma_round_admitted (comma_shift_position k source)"
  by (cases source) simp_all

lemma comma_return_round_budget:
  assumes "comma_round_admitted source"
  shows "Suc (9-comma_sector_number source) \<le> 9"
proof (cases source)
  case (Comma_Entry f delta x)
  then show ?thesis using assms
    by (simp add: comma_round_admitted.simps comma_sector_number.simps; arith)
next
  case (Comma_Near f delta headroom)
  then show ?thesis using assms
    by (simp add: comma_round_admitted.simps comma_sector_number.simps; arith)
qed

lemma comma_return_fast_round_shift:
  assumes valid: "comma_round_admitted source"
  shows "comma_fast_round_aux 9 r (comma_shift_position k source) =
    comma_shift_round_result k
      (comma_fast_round_aux 9 ((r+k) mod 924) source)"
proof -
  have shifted_valid: "comma_round_admitted (comma_shift_position k source)"
    by (rule comma_return_shift_admitted[OF valid])
  have budget: "Suc (9-comma_sector_number source) \<le> 9"
    by (rule comma_return_round_budget[OF valid])
  have shifted_budget:
    "Suc (9-comma_sector_number (comma_shift_position k source)) \<le> 9"
    by (rule comma_return_round_budget[OF shifted_valid])
  have left: "comma_fast_round_aux 9 r (comma_shift_position k source) =
      snd (snd (comma_round_close r (comma_shift_position k source)))"
    by (rule comma_fast_round_aux_correct[OF shifted_valid shifted_budget])
  have right: "comma_fast_round_aux 9 ((r+k) mod 924) source =
      snd (snd (comma_round_close ((r+k) mod 924) source))"
    by (rule comma_fast_round_aux_correct[OF valid budget])
  show ?thesis
    using left right comma_round_close_phase_shift[of r k source]
    by (cases "comma_round_close ((r+k) mod 924) source")
      (simp add: comma_shift_round_close_def)
qed

lemma comma_round_reaches_phase_transport:
  assumes reaches: "comma_round_reaches phase source outcome"
  shows "\<forall>r k. phase=(r+k) mod 924 \<longrightarrow>
    comma_round_admitted source \<longrightarrow>
    comma_round_reaches r (comma_shift_position k source)
      (comma_return_shift_outcome k outcome)"
  using reaches
proof (induction rule: comma_round_reaches.induct)
  case (fork source a d)
  show ?case
  proof (intro allI impI)
    fix r k
    assume phase: "phase=(r+k) mod 924"
      and valid: "comma_round_admitted source"
    have shifted:
      "comma_fast_round_aux 9 r (comma_shift_position k source) =
        Comma_Round_Fork a (d+k)"
      using comma_return_fast_round_shift[OF valid, of r k] phase fork.hyps
      by simp
    show "comma_round_reaches r (comma_shift_position k source)
        (comma_return_shift_outcome k (Comma_Fork_At a d))"
      by (simp only: comma_return_shift_outcome.simps;
        rule comma_round_reaches.fork[OF shifted])
  qed
next
  case (landmine source d)
  show ?case
  proof (intro allI impI)
    fix r k
    assume phase: "phase=(r+k) mod 924"
      and valid: "comma_round_admitted source"
    have shifted:
      "comma_fast_round_aux 9 r (comma_shift_position k source) =
        Comma_Round_Landmine (d+k)"
      using comma_return_fast_round_shift[OF valid, of r k] phase landmine.hyps
      by simp
    show "comma_round_reaches r (comma_shift_position k source)
        (comma_return_shift_outcome k (Comma_Landmine_At d))"
      by (simp only: comma_return_shift_outcome.simps;
        rule comma_round_reaches.landmine[OF shifted])
  qed
next
  case (crossing source target outcome)
  show ?case
  proof (intro allI impI)
    fix r k
    assume phase: "phase=(r+k) mod 924"
      and valid: "comma_round_admitted source"
    have enough: "Suc (9-comma_sector_number source) \<le> 9"
      by (rule comma_return_round_budget[OF valid])
    have close_eq: "comma_fast_round_aux 9 phase source =
        snd (snd (comma_round_close phase source))"
      by (rule comma_fast_round_aux_correct[OF valid enough])
    obtain steps terminal result where close:
      "comma_round_close phase source=(steps,terminal,result)"
      by (cases "comma_round_close phase source") auto
    have result: "result=Comma_Round_Cross target"
      using crossing.hyps(1) close_eq close by simp
    have close_cross:
      "comma_round_close phase source=(steps,terminal,Comma_Round_Cross target)"
      using close result by simp
    have prefix: "comma_round_prefix_steps (Suc steps) phase source target"
      by (rule comma_round_close_cross_prefix[OF close_cross])
    have target_valid: "comma_round_admitted target"
      by (rule comma_round_prefix_admitted[OF prefix valid])
    have tail: "comma_round_reaches r (comma_shift_position k target)
        (comma_return_shift_outcome k outcome)"
      using crossing.IH[rule_format, of r k] phase target_valid by blast
    have shifted:
      "comma_fast_round_aux 9 r (comma_shift_position k source) =
        Comma_Round_Cross (comma_shift_position k target)"
      using comma_return_fast_round_shift[OF valid, of r k] phase crossing.hyps(1)
      by simp
    show "comma_round_reaches r (comma_shift_position k source)
        (comma_return_shift_outcome k outcome)"
      by (rule comma_round_reaches.crossing[OF shifted tail])
  qed
qed

corollary comma_round_reaches_entry_rebased:
  assumes valid: "comma_round_admitted (Comma_Entry f 0 x)"
    and tail: "comma_round_reaches ((r+d) mod 924)
      (Comma_Entry f 0 x) outcome"
  shows "comma_round_reaches r (Comma_Entry f d x)
    (comma_return_shift_outcome d outcome)"
  using comma_round_reaches_phase_transport[OF tail, rule_format, of r d]
    valid by simp

lemma comma_return_normalized_round:
  assumes offset: "x \<le> 90"
  obtains n t event where
    "comma_round_close ((r+d) mod 924) (Comma_Entry 1 0 x) = (n,t,event)"
    "comma_fast_round_aux 9 r (Comma_Entry 1 d x) =
      comma_shift_round_result d event"
    "comma_decade_control (Comma_Decade ((r+d) mod 924) x) =
      comma_decade_decode ((r+d) mod 924) event"
proof -
  let ?phase = "(r+d) mod 924"
  have valid: "comma_round_admitted (Comma_Entry 1 0 x)" using offset by simp
  obtain n t event where close:
    "comma_round_close ?phase (Comma_Entry 1 0 x) = (n,t,event)"
    by (cases "comma_round_close ?phase (Comma_Entry 1 0 x)") auto
  have normalized: "comma_fast_round_aux 9 ?phase (Comma_Entry 1 0 x) = event"
    using comma_fast_round_aux_correct[OF valid comma_return_round_budget[OF valid],
      of ?phase] close by simp
  have shifted: "comma_fast_round_aux 9 r (Comma_Entry 1 d x) =
      comma_shift_round_result d event"
    using comma_return_fast_round_shift[OF valid, of r d] normalized by simp
  show thesis by (rule that[OF close shifted])
    (simp only: comma_decade_control.simps close prod.case)
qed

lemma comma_round_reaches_entry_summary:
  assumes reaches: "comma_round_reaches r source outcome"
    and entry: "source = Comma_Entry 1 d x" and offset: "x \<le> 90"
  shows "\<exists>height terminal. comma_decade_exact_summary
    (Comma_Decade ((r+d) mod 924) x) height terminal \<and>
    outcome = comma_summary_outcome (height+d) terminal"
  using reaches entry offset
proof (induction arbitrary: d x rule: comma_round_reaches.induct)
  case (fork source a stop)
  let ?s = "Comma_Decade ((r+d) mod 924) x"
  obtain n t event where shifted:
    "comma_fast_round_aux 9 r (Comma_Entry 1 d x) = comma_shift_round_result d event"
    and control: "comma_decade_control ?s = comma_decade_decode ((r+d) mod 924) event"
    using comma_return_normalized_round[OF fork.prems(2), of r d] by blast
  obtain delta where event: "event = Comma_Round_Fork a delta" and stop: "stop = delta+d"
    using shifted fork.hyps fork.prems(1)
    by (cases event) auto
  have admitted: "comma_decade_admitted ?s" using fork.prems(2) by simp
  have fork_control: "comma_decade_control ?s = Comma_Decade_Fork a delta"
    using control event by simp
  have "delta=0" using comma_decade_terminal_delta(1)[OF admitted fork_control] .
  then have summary: "comma_decade_exact_summary ?s 0 (Comma_Terminal_Fork a)"
    using fork_control by (intro comma_decade_exact_summary.fork) simp
  show ?case
    by (intro exI[where x=0] exI[where x="Comma_Terminal_Fork a"] conjI)
      (use summary stop \<open>delta=0\<close> in simp_all)
next
  case (landmine source stop)
  let ?s = "Comma_Decade ((r+d) mod 924) x"
  obtain n t event where shifted:
    "comma_fast_round_aux 9 r (Comma_Entry 1 d x) = comma_shift_round_result d event"
    and control: "comma_decade_control ?s = comma_decade_decode ((r+d) mod 924) event"
    using comma_return_normalized_round[OF landmine.prems(2), of r d] by blast
  obtain delta where event: "event = Comma_Round_Landmine delta" and stop: "stop = delta+d"
    using shifted landmine.hyps landmine.prems(1)
    by (cases event) auto
  have admitted: "comma_decade_admitted ?s" using landmine.prems(2) by simp
  have landmine_control: "comma_decade_control ?s = Comma_Decade_Landmine delta"
    using control event by simp
  have "delta=0" using comma_decade_terminal_delta(2)[OF admitted landmine_control] .
  then have summary: "comma_decade_exact_summary ?s 0 Comma_Terminal_Landmine"
    using landmine_control by (intro comma_decade_exact_summary.landmine) simp
  show ?case
    by (intro exI[where x=0] exI[where x=Comma_Terminal_Landmine] conjI)
      (use summary stop \<open>delta=0\<close> in simp_all)
next
  case (crossing source target outcome)
  let ?phase = "(r+d) mod 924"
  let ?s = "Comma_Decade ?phase x"
  obtain n t event where close:
    "comma_round_close ?phase (Comma_Entry 1 0 x) = (n,t,event)"
    and shifted:
    "comma_fast_round_aux 9 r (Comma_Entry 1 d x) = comma_shift_round_result d event"
    and control: "comma_decade_control ?s = comma_decade_decode ?phase event"
    using comma_return_normalized_round[OF crossing.prems(2), of r d] by blast
  obtain receiver where event: "event = Comma_Round_Cross receiver"
    and target: "target = comma_shift_position d receiver"
    using shifted crossing.hyps(1) crossing.prems(1)
    by (cases event) auto
  have valid: "comma_round_admitted (Comma_Entry 1 0 x)" using crossing.prems(2) by simp
  obtain y where bound: "y \<le> 90" and receiver: "receiver=Comma_Entry 1 1 y"
    using comma_round_close_crossing_phase[OF _ valid] close event by force
  have receiving: "target = Comma_Entry 1 (Suc d) y"
    using target receiver by simp
  let ?next = "Comma_Decade ((r+Suc d) mod 924) y"
  have step: "comma_decade_control ?s = Comma_Decade_Continue ?next"
    using control event receiver bound by (simp add: mod_Suc_eq)
  obtain h terminal where summary: "comma_decade_exact_summary ?next h terminal"
    and outcome: "outcome = comma_summary_outcome (h+Suc d) terminal"
    using crossing.IH[OF receiving bound] by blast
  have result: "comma_decade_exact_summary ?s (Suc h) terminal"
    by (rule comma_decade_exact_summary.crossing[OF step summary])
  show ?case
    by (intro exI[where x="Suc h"] exI[where x=terminal] conjI)
      (use result outcome in simp_all)
qed

lemma comma_round_reaches_semantic:
  assumes reaches: "comma_round_reaches r source outcome"
    and valid: "comma_round_admitted source"
  shows "comma_semantic_round_outcome r source outcome"
proof -
  obtain n t event where close: "comma_round_close r source = (n,t,event)"
    by (cases "comma_round_close r source") auto
  have fast: "comma_fast_round_aux 9 r source = event"
    using comma_fast_round_aux_correct[OF valid comma_return_round_budget[OF valid], of r]
      close by simp
  have resume: "comma_semantic_resume r event outcome"
    using reaches
  proof (cases rule: comma_round_reaches.cases)
    case (fork a d)
    then show ?thesis using fast by simp
  next
    case (landmine d)
    then show ?thesis using fast by simp
  next
    case (crossing target)
    have event: "event = Comma_Round_Cross target" using fast crossing by simp
    have crossed: "comma_round_close r source = (n,t,Comma_Round_Cross target)"
      using close event by simp
    obtain x where offset: "x \<le> 90"
      and target: "target = Comma_Entry 1 (Suc (comma_round_delta source)) x"
      using comma_round_close_crossing_phase[OF crossed valid] by blast
    have "\<exists>height terminal. comma_decade_exact_summary
      (Comma_Decade ((r+Suc (comma_round_delta source)) mod 924) x) height terminal \<and>
      outcome = comma_summary_outcome (height+Suc (comma_round_delta source)) terminal"
      by (rule comma_round_reaches_entry_summary[OF crossing(2) target offset])
    then show ?thesis using event target offset by simp
  qed
  show ?thesis using close resume by (simp add: comma_semantic_round_outcome_def)
qed

lemma comma_round_reaches_macro:
  assumes valid: "comma_boundary_valid q"
    and trace: "comma_round_reaches (snd (snd q)) (comma_finite_initial q) outcome"
  shows "comma_semantic_macro_defined q" "comma_semantic_total_macro q=outcome"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using valid by (cases q; auto simp: comma_boundary_valid_def
      comma_finite_initial_def split: comma_boundary_kind.splits)
  have semantic: "comma_boundary_summary_semantics q outcome"
    using comma_round_reaches_semantic[OF trace admitted] valid
    by (simp add: comma_boundary_summary_semantics_iff)
  then show "comma_semantic_macro_defined q" "comma_semantic_total_macro q=outcome"
    using comma_semantic_total_macro_agrees
    by (auto simp: comma_semantic_macro_defined_def)
qed

ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_return_shift_admitted comma_return_round_budget
      comma_return_fast_round_shift
      comma_round_reaches_phase_transport comma_round_reaches_entry_rebased
      comma_round_reaches_entry_summary comma_round_reaches_semantic comma_round_reaches_macro})
    then () else error "Comma return induction depends on an oracle";
\<close>
end
