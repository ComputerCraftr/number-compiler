theory Comma_Semantic_Boundary
  imports Comma_Boundary_Summary_Semantics.Comma_Boundary_Summary_Semantics
    Comma_Round_Weights.Comma_Round_Weights
begin

text \<open>
A source round fixes its complete physical event.  A continuing event carries
its own displacement and admitted receiving chart.  The receiving summary
specifies the exact number of crossings and ordered terminal label.
\<close>

lemma comma_decade_exact_summary_unique:
  assumes left: "comma_decade_exact_summary s h label"
    and right: "comma_decade_exact_summary s h' label'"
  shows "h = h' \<and> label = label'"
  using left right
proof (induction arbitrary: h' label' rule: comma_decade_exact_summary.induct)
  case (fork s a)
  from fork.prems show ?case
    by (cases rule: comma_decade_exact_summary.cases) (use fork.hyps in auto)
next
  case (landmine s)
  from landmine.prems show ?case
    by (cases rule: comma_decade_exact_summary.cases) (use landmine.hyps in auto)
next
  case (crossing s target h label)
  note move = crossing.hyps(1)
  note unique = crossing.IH
  from crossing.prems show ?case
  proof (cases rule: comma_decade_exact_summary.cases)
    case (fork a)
    then show ?thesis using move by simp
  next
    case landmine
    then show ?thesis using move by simp
  next
    case crossing
    then show ?thesis using move unique
      by (metis comma_decade_outcome.inject nat.inject)
  qed
qed

fun comma_semantic_resume ::
  "nat \<Rightarrow> comma_round_result \<Rightarrow> comma_finite_outcome \<Rightarrow> bool" where
  "comma_semantic_resume r (Comma_Round_Fork a d) outcome =
    (outcome = Comma_Fork_At a d)"
| "comma_semantic_resume r (Comma_Round_Landmine d) outcome =
    (outcome = Comma_Landmine_At d)"
| "comma_semantic_resume r (Comma_Round_Cross (Comma_Entry f d x)) outcome =
    (f = 1 \<and> comma_decade_admitted (Comma_Decade ((r+d) mod 924) x) \<and>
      (\<exists>height terminal. comma_decade_exact_summary
        (Comma_Decade ((r+d) mod 924) x) height terminal \<and>
        outcome = comma_summary_outcome (height+d) terminal))"
| "comma_semantic_resume r (Comma_Round_Cross (Comma_Near f d h)) outcome = False"
| "comma_semantic_resume r Comma_Round_Invalid outcome = False"

definition comma_semantic_round_outcome ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_outcome \<Rightarrow> bool" where
  "comma_semantic_round_outcome r source outcome =
    comma_semantic_resume r (snd (snd (comma_round_close r source))) outcome"

lemma comma_boundary_summary_semantics_iff:
  "comma_boundary_summary_semantics q outcome =
    (comma_boundary_valid q \<and>
      comma_semantic_round_outcome (snd (snd q)) (comma_finite_initial q) outcome)"
  by (cases q; cases "comma_round_close (snd (snd q)) (comma_finite_initial q)")
    (auto simp: comma_boundary_summary_semantics_def comma_semantic_round_outcome_def
      Let_def split: prod.splits comma_round_result.splits comma_finite_position.splits if_splits)

lemma comma_semantic_resume_unique:
  assumes "comma_semantic_resume r event left" "comma_semantic_resume r event right"
  shows "left = right"
  using assms
proof (cases event)
  case (Comma_Round_Cross target)
  then show ?thesis using assms
    by (cases target) (auto dest: comma_decade_exact_summary_unique)
qed auto

lemma comma_semantic_round_outcome_unique:
  assumes "comma_semantic_round_outcome r source left"
    "comma_semantic_round_outcome r source right"
  shows "left = right"
  using assms comma_semantic_resume_unique by (auto simp: comma_semantic_round_outcome_def)

lemma comma_semantic_macro_unique:
  assumes "comma_boundary_summary_semantics q left" "comma_boundary_summary_semantics q right"
  shows "left = right"
  using assms comma_semantic_round_outcome_unique by (auto simp: comma_boundary_summary_semantics_iff)

lemma comma_semantic_round_source_weight:
  assumes "comma_semantic_round_outcome r source outcome"
  shows "\<exists>n terminal event weight.
    comma_round_close r source = (n,terminal,event) \<and>
    comma_semantic_resume r event outcome \<and>
    comma_round_weighted_prefix p r n source terminal weight"
proof -
  obtain n terminal event where close:
    "comma_round_close r source = (n,terminal,event)"
    by (cases "comma_round_close r source") auto
  obtain weight where path: "comma_round_weighted_prefix p r n source terminal weight"
    using comma_round_close_has_weighted_prefix[OF close] by blast
  show ?thesis using close path assms by (auto simp: comma_semantic_round_outcome_def)
qed

definition comma_semantic_summary_checked ::
  "(comma_decade_state \<Rightarrow> nat) \<Rightarrow>
    (comma_decade_state \<Rightarrow> comma_decade_terminal) \<Rightarrow> bool" where
  "comma_semantic_summary_checked height terminal =
    (\<forall>s. comma_decade_admitted s \<longrightarrow>
      comma_decade_summary_step height terminal s)"

text \<open>This compatibility conversion concerns an independently checked
legacy rectangle.  Its fast-control refinement is not native source authority.\<close>

lemma comma_checked_summary_to_semantic:
  assumes checked: "comma_decade_summary_checked height terminal"
  shows "comma_semantic_summary_checked height terminal"
proof (unfold comma_semantic_summary_checked_def, intro allI impI)
  fix s assume admitted: "comma_decade_admitted s"
  have fast: "comma_fast_decade_summary_step height terminal s"
    by (rule comma_decade_summary_row[OF checked admitted])
  show "comma_decade_summary_step height terminal s"
    by (rule comma_fast_decade_summary_step_to_canonical[OF admitted fast])
qed

definition comma_semantic_total_boundary ::
  "(comma_decade_state \<Rightarrow> nat) \<Rightarrow>
    (comma_decade_state \<Rightarrow> comma_decade_terminal) \<Rightarrow>
    comma_boundary_state \<Rightarrow> comma_finite_outcome option" where
  "comma_semantic_total_boundary height terminal q =
    (if comma_boundary_valid q then
      comma_decade_summary_resume height terminal (snd (snd q))
        (snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q))))
     else None)"

lemma comma_semantic_summary_resume:
  assumes checked: "comma_semantic_summary_checked height terminal"
    and computed: "comma_decade_summary_resume height terminal r event = Some outcome"
  shows "comma_semantic_resume r event outcome"
proof (cases event)
  case (Comma_Round_Fork a d)
  then show ?thesis using computed by simp
next
  case (Comma_Round_Landmine d)
  then show ?thesis using computed by simp
next
  case (Comma_Round_Cross target)
  obtain d x where target: "target = Comma_Entry 1 d x"
    and valid: "comma_decade_admitted (Comma_Decade ((r+d) mod 924) x)"
    and outcome: "outcome = comma_summary_outcome
      (height (Comma_Decade ((r+d) mod 924) x) + d)
      (terminal (Comma_Decade ((r+d) mod 924) x))"
    using computed by (cases target; auto simp: Comma_Round_Cross Let_def split: if_splits)
  have recurrence: "\<And>s. comma_decade_admitted s \<Longrightarrow>
    comma_decade_summary_step height terminal s"
    using checked by (auto simp: comma_semantic_summary_checked_def)
  have summary: "comma_decade_exact_summary (Comma_Decade ((r+d) mod 924) x)
      (height (Comma_Decade ((r+d) mod 924) x))
      (terminal (Comma_Decade ((r+d) mod 924) x))"
    by (rule comma_decade_summary_recurrence_sound[OF recurrence valid])
  show ?thesis using Comma_Round_Cross target valid outcome summary by auto
next
  case Comma_Round_Invalid
  then show ?thesis using computed by simp
qed

theorem comma_semantic_total_boundary_refines:
  assumes checked: "comma_semantic_summary_checked height terminal"
    and computed: "comma_semantic_total_boundary height terminal q=Some outcome"
  shows "comma_boundary_summary_semantics q outcome"
proof -
  have valid: "comma_boundary_valid q" and
    resume: "comma_decade_summary_resume height terminal (snd (snd q))
      (snd (snd (comma_round_close (snd (snd q)) (comma_finite_initial q))))=Some outcome"
    using computed by (auto simp: comma_semantic_total_boundary_def split: if_splits)
  have "comma_semantic_round_outcome (snd (snd q)) (comma_finite_initial q) outcome"
    using comma_semantic_summary_resume[OF checked resume]
    by (simp add: comma_semantic_round_outcome_def)
  then show ?thesis using valid by (simp add: comma_boundary_summary_semantics_iff)
qed

theorem comma_semantic_total_boundary_defined:
  assumes valid: "comma_boundary_valid q"
  obtains outcome where "comma_semantic_total_boundary height terminal q = Some outcome"
proof -
  obtain kind a r where q: "q=(kind,a,r)" by (cases q) auto
  let ?source = "comma_finite_initial q"
  have admitted: "comma_round_admitted ?source"
    and delta: "comma_round_delta ?source=0"
    using valid by (cases kind; auto simp: q comma_boundary_valid_def comma_finite_initial_def)+
  obtain n t event where close: "comma_round_close r ?source=(n,t,event)"
    by (cases "comma_round_close r ?source") auto
  have not_invalid: "event\<noteq>Comma_Round_Invalid"
    by (rule comma_round_close_admitted(2)[OF close admitted])
  show thesis
  proof (cases event)
    case (Comma_Round_Fork b d)
    have computed: "comma_semantic_total_boundary height terminal q = Some (Comma_Fork_At b d)"
      using valid close Comma_Round_Fork by (simp add: comma_semantic_total_boundary_def q)
    show thesis by (rule that[OF computed])
  next
    case (Comma_Round_Landmine d)
    have computed: "comma_semantic_total_boundary height terminal q = Some (Comma_Landmine_At d)"
      using valid close Comma_Round_Landmine by (simp add: comma_semantic_total_boundary_def q)
    show thesis by (rule that[OF computed])
  next
    case (Comma_Round_Cross target)
    obtain x where x: "x\<le>90" "target=Comma_Entry 1 1 x"
      using comma_round_close_crossing_phase[of r ?source n t target]
        close Comma_Round_Cross admitted delta by auto
    let ?s = "Comma_Decade ((r+1) mod 924) x"
    let ?outcome = "comma_summary_outcome (height ?s+1) (terminal ?s)"
    have computed: "comma_semantic_total_boundary height terminal q = Some ?outcome"
      using valid close Comma_Round_Cross x
      by (simp add: comma_semantic_total_boundary_def q Let_def)
    show thesis by (rule that[OF computed])
  next
    case Comma_Round_Invalid
    then show thesis using not_invalid by contradiction
  qed
qed

theorem comma_semantic_total_boundary_checked:
  assumes checked: "comma_semantic_summary_checked height terminal"
    and valid: "comma_boundary_valid q"
  obtains outcome where
    "comma_semantic_total_boundary height terminal q = Some outcome"
    "comma_boundary_summary_semantics q outcome"
proof -
  obtain outcome where computed:
    "comma_semantic_total_boundary height terminal q = Some outcome"
    by (rule comma_semantic_total_boundary_defined[OF valid]) blast
  show thesis by (rule that[OF computed comma_semantic_total_boundary_refines[OF checked computed]])
qed

text \<open>
The weighted relation keeps the actual source of every composed round and its
terminal position.  Prefix weights come from the checked chart-weight relation.
The physical crossing is one further unit of elapsed weight.  The relation
does not identify a weight by the number of decade crossings.
\<close>

inductive comma_semantic_weighted_round ::
  "nat \<Rightarrow> nat \<Rightarrow> comma_finite_position \<Rightarrow>
    comma_finite_outcome \<Rightarrow> nat \<Rightarrow> comma_finite_position \<Rightarrow> bool" where
  fork: "comma_round_close r source = (n, terminal, Comma_Round_Fork a d) \<Longrightarrow>
    comma_round_weighted_prefix p r n source terminal weight \<Longrightarrow>
    comma_semantic_weighted_round p r source (Comma_Fork_At a d) weight terminal"
| landmine: "comma_round_close r source = (n, terminal, Comma_Round_Landmine d) \<Longrightarrow>
    comma_round_weighted_prefix p r n source terminal weight \<Longrightarrow>
    comma_semantic_weighted_round p r source (Comma_Landmine_At d) weight terminal"
| crossing: "comma_round_close r source = (n, terminal, Comma_Round_Cross target) \<Longrightarrow>
    comma_round_weighted_prefix p r n source terminal weight \<Longrightarrow>
    comma_semantic_weighted_round p r target outcome rest final_pos \<Longrightarrow>
    comma_semantic_weighted_round p r source outcome (weight + 1 + rest) final_pos"

definition comma_semantic_weighted_macro ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    comma_finite_outcome \<Rightarrow> nat \<Rightarrow> comma_finite_position \<Rightarrow> bool" where
  "comma_semantic_weighted_macro p q outcome elapsed terminal =
    (p \<ge> 5 \<and> comma_boundary_summary_semantics q outcome \<and>
      p mod 924 = snd (snd q) \<and>
      comma_semantic_weighted_round p (snd (snd q)) (comma_finite_initial q)
        outcome elapsed terminal)"

lemma comma_semantic_weighted_macro_outcome:
  assumes "comma_semantic_weighted_macro p q outcome elapsed terminal"
  shows "comma_boundary_summary_semantics q outcome"
  using assms by (simp add: comma_semantic_weighted_macro_def)

lemma comma_round_weighted_prefix_unique:
  assumes left: "comma_round_weighted_prefix p r n source terminal weight"
    and right: "comma_round_weighted_prefix p r n source terminal' weight'"
  shows "terminal = terminal' \<and> weight = weight'"
  using left right
proof (induction n arbitrary: source terminal weight terminal' weight')
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (auto simp: comma_round_weighted_prefix_suc)
qed

lemma comma_semantic_weighted_round_unique:
  assumes left: "comma_semantic_weighted_round p r source outcome weight terminal"
    and right: "comma_semantic_weighted_round p r source outcome' weight' terminal'"
  shows "outcome=outcome' \<and> weight=weight' \<and> terminal=terminal'"
  using left right
proof (induction arbitrary: outcome' weight' terminal' rule: comma_semantic_weighted_round.induct)
  case (fork r source n t a d p w)
  from fork.prems show ?case
    by (cases rule: comma_semantic_weighted_round.cases)
      (use fork.hyps in \<open>auto dest: comma_round_weighted_prefix_unique\<close>)
next
  case (landmine r source n t d p w)
  from landmine.prems show ?case
    by (cases rule: comma_semantic_weighted_round.cases)
      (use landmine.hyps in \<open>auto dest: comma_round_weighted_prefix_unique\<close>)
next
  case (crossing r source n t target p w outcome rest final_pos)
  note close = crossing.hyps(1)
  note prefix = crossing.hyps(2)
  note unique = crossing.IH
  from crossing.prems show ?case
  proof (cases rule: comma_semantic_weighted_round.cases)
    case fork
    then show ?thesis using close by simp
  next
    case landmine
    then show ?thesis using close by simp
  next
    case crossing
    then show ?thesis using close prefix unique comma_round_weighted_prefix_unique
      by (metis comma_round_result.inject prod.inject)
  qed
qed

lemma comma_semantic_weighted_round_terminal:
  assumes trace: "comma_semantic_weighted_round p r source outcome elapsed terminal"
  shows "case outcome of
    Comma_Fork_At a d \<Rightarrow> comma_finite_step (r mod 924) terminal = Comma_Fork a d
  | Comma_Landmine_At d \<Rightarrow> comma_finite_step (r mod 924) terminal = Comma_Landmine d"
  using trace
proof (induction rule: comma_semantic_weighted_round.induct)
  case (fork r source n t a d p w)
  then show ?case using comma_round_close_refines_trace[OF fork.hyps(1)] by simp
next
  case (landmine r source n t d p w)
  then show ?case using comma_round_close_refines_trace[OF landmine.hyps(1)] by simp
next
  case crossing
  then show ?case by simp
qed

lemma comma_semantic_weighted_macro_unique:
  assumes "comma_semantic_weighted_macro p q outcome weight terminal"
    "comma_semantic_weighted_macro p q outcome' weight' terminal'"
  shows "outcome=outcome' \<and> weight=weight' \<and> terminal=terminal'"
  using assms comma_semantic_weighted_round_unique
  by (auto simp: comma_semantic_weighted_macro_def)

lemma comma_semantic_weighted_round_first_prefix:
  assumes "comma_semantic_weighted_round p r source outcome elapsed terminal"
  shows "\<exists>n intermediate result weight.
    comma_round_close r source = (n, intermediate, result) \<and>
    comma_round_weighted_prefix p r n source intermediate weight"
  using assms by (cases rule: comma_semantic_weighted_round.cases) blast+

lemma comma_decade_exact_summary_weighted:
  assumes summary: "comma_decade_exact_summary s height terminal"
    and valid: "comma_decade_admitted s"
    and state: "s = Comma_Decade ((r+d) mod 924) x"
  shows "\<exists>weight final_pos. comma_semantic_weighted_round p r (Comma_Entry 1 d x)
      (comma_summary_outcome (height+d) terminal) weight final_pos"
  using summary valid state
proof (induction arbitrary: r d x rule: comma_decade_exact_summary.induct)
  case (fork s a)
  let ?phase = "(r+d) mod 924"
  obtain n t event where close: "comma_round_close ?phase (Comma_Entry 1 0 x)=(n,t,event)"
    by (cases "comma_round_close ?phase (Comma_Entry 1 0 x)") auto
  have decode: "comma_decade_decode ?phase event=Comma_Decade_Fork a 0"
    using fork.hyps fork.prems by (simp only: comma_decade_control.simps close prod.case)
  have no_cross: "\<And>target. comma_decade_decode ?phase (Comma_Round_Cross target) \<noteq>
      Comma_Decade_Fork a 0"
    by (case_tac target) simp_all
  have event: "event=Comma_Round_Fork a 0"
    using decode no_cross by (cases event) auto
  have shifted: "comma_round_close r (Comma_Entry 1 d x) =
      (n,comma_shift_position d t,Comma_Round_Fork a d)"
    using comma_round_close_phase_shift[of r d "Comma_Entry 1 0 x"] close event
    by (simp add: comma_shift_round_close_def)
  obtain weight where prefix:
    "comma_round_weighted_prefix p r n (Comma_Entry 1 d x) (comma_shift_position d t) weight"
    using comma_round_close_has_weighted_prefix[OF shifted] by blast
  show ?case
    using comma_semantic_weighted_round.fork[OF shifted prefix] by auto
next
  case (landmine s)
  let ?phase = "(r+d) mod 924"
  obtain n t event where close: "comma_round_close ?phase (Comma_Entry 1 0 x)=(n,t,event)"
    by (cases "comma_round_close ?phase (Comma_Entry 1 0 x)") auto
  have decode: "comma_decade_decode ?phase event=Comma_Decade_Landmine 0"
    using landmine.hyps landmine.prems by (simp only: comma_decade_control.simps close prod.case)
  have no_cross: "\<And>target. comma_decade_decode ?phase (Comma_Round_Cross target) \<noteq>
      Comma_Decade_Landmine 0"
    by (case_tac target) simp_all
  have event: "event=Comma_Round_Landmine 0"
    using decode no_cross by (cases event) auto
  have shifted: "comma_round_close r (Comma_Entry 1 d x) =
      (n,comma_shift_position d t,Comma_Round_Landmine d)"
    using comma_round_close_phase_shift[of r d "Comma_Entry 1 0 x"] close event
    by (simp add: comma_shift_round_close_def)
  obtain weight where prefix:
    "comma_round_weighted_prefix p r n (Comma_Entry 1 d x) (comma_shift_position d t) weight"
    using comma_round_close_has_weighted_prefix[OF shifted] by blast
  show ?case
    using comma_semantic_weighted_round.landmine[OF shifted prefix] by auto
next
  case (crossing s next_state h terminal)
  let ?phase = "(r+d) mod 924"
  obtain n t event where close: "comma_round_close ?phase (Comma_Entry 1 0 x)=(n,t,event)"
    by (cases "comma_round_close ?phase (Comma_Entry 1 0 x)") auto
  have decode: "comma_decade_decode ?phase event=Comma_Decade_Continue next_state"
    using crossing.hyps(1) crossing.prems by
      (simp only: comma_decade_control.simps close prod.case)
  obtain target where event: "event=Comma_Round_Cross target"
    using decode by (cases event; auto simp: comma_decade_decode.simps split: comma_finite_position.splits if_splits)
  have entry: "comma_round_admitted (Comma_Entry 1 0 x)"
    using crossing.prems by simp
  obtain y where y: "y\<le>90" "target=Comma_Entry 1 1 y"
    using comma_round_close_crossing_phase[of ?phase "Comma_Entry 1 0 x" n t target]
      close event entry by auto
  have target: "next_state=Comma_Decade ((?phase+1) mod 924) y"
    using decode by (simp add: event y)
  have valid_next: "comma_decade_admitted next_state" using target y by simp
  have phase_next: "((?phase+1) mod 924) = ((r+(1+d)) mod 924)"
    by (simp add: mod_Suc_eq add.assoc add.commute)
  obtain rest final_pos where tail:
    "comma_semantic_weighted_round p r (Comma_Entry 1 (1+d) y)
      (comma_summary_outcome (h+(1+d)) terminal) rest final_pos"
    using crossing.IH[OF valid_next, of r "1+d" y] target phase_next by blast
  have shifted: "comma_round_close r (Comma_Entry 1 d x) =
      (n,comma_shift_position d t,Comma_Round_Cross (Comma_Entry 1 (1+d) y))"
    using comma_round_close_phase_shift[of r d "Comma_Entry 1 0 x"] close event y
    by (simp add: comma_shift_round_close_def)
  obtain weight where prefix:
    "comma_round_weighted_prefix p r n (Comma_Entry 1 d x) (comma_shift_position d t) weight"
    using comma_round_close_has_weighted_prefix[OF shifted] by blast
  have combined: "comma_semantic_weighted_round p r (Comma_Entry 1 d x)
      (comma_summary_outcome (h+(1+d)) terminal) (weight+1+rest) final_pos"
    by (rule comma_semantic_weighted_round.crossing[OF shifted prefix tail])
  show ?case using combined by (auto simp: add.assoc add.commute)
qed

theorem comma_semantic_macro_has_weight:
  assumes semantic: "comma_boundary_summary_semantics q outcome" and exponent: "5\<le>p"
    and phase: "p mod 924 = snd (snd q)"
  shows "\<exists>weight terminal. comma_semantic_weighted_macro p q outcome weight terminal"
proof -
  let ?r = "snd (snd q)"
  let ?source = "comma_finite_initial q"
  have valid: "comma_boundary_valid q" and
    source: "comma_semantic_round_outcome ?r ?source outcome"
    using semantic by (simp_all add: comma_boundary_summary_semantics_iff)
  obtain n t event where close: "comma_round_close ?r ?source = (n,t,event)"
    by (cases "comma_round_close ?r ?source") auto
  have resume: "comma_semantic_resume ?r event outcome"
    using source close by (simp add: comma_semantic_round_outcome_def)
  show ?thesis
  proof (cases event)
    case (Comma_Round_Fork a d)
    obtain weight where prefix: "comma_round_weighted_prefix p ?r n ?source t weight"
      using comma_round_close_has_weighted_prefix[OF close] by blast
    have "comma_semantic_weighted_round p ?r ?source outcome weight t"
      using comma_semantic_weighted_round.fork[of ?r ?source n t a d p weight]
        close prefix resume Comma_Round_Fork by simp
    then show ?thesis using semantic phase exponent
      by (auto simp: comma_semantic_weighted_macro_def)
  next
    case (Comma_Round_Landmine d)
    obtain weight where prefix: "comma_round_weighted_prefix p ?r n ?source t weight"
      using comma_round_close_has_weighted_prefix[OF close] by blast
    have "comma_semantic_weighted_round p ?r ?source outcome weight t"
      using comma_semantic_weighted_round.landmine[of ?r ?source n t d p weight]
        close prefix resume Comma_Round_Landmine by simp
    then show ?thesis using semantic phase exponent
      by (auto simp: comma_semantic_weighted_macro_def)
  next
    case (Comma_Round_Cross target)
    obtain d x h label where target: "target=Comma_Entry 1 d x"
      and state: "comma_decade_admitted (Comma_Decade ((?r+d) mod 924) x)"
      and summary: "comma_decade_exact_summary (Comma_Decade ((?r+d) mod 924) x) h label"
      and outcome: "outcome=comma_summary_outcome (h+d) label"
      using resume Comma_Round_Cross by (cases target) auto
    obtain rest final_pos where tail:
      "comma_semantic_weighted_round p ?r target outcome rest final_pos"
      using comma_decade_exact_summary_weighted[OF summary state refl, of p]
        target outcome by blast
    obtain weight where prefix: "comma_round_weighted_prefix p ?r n ?source t weight"
      using comma_round_close_has_weighted_prefix[OF close] by blast
    have "comma_semantic_weighted_round p ?r ?source outcome (weight+1+rest) final_pos"
      using comma_semantic_weighted_round.crossing[OF _ prefix tail] close Comma_Round_Cross by simp
    then show ?thesis using semantic phase exponent
      by (auto simp: comma_semantic_weighted_macro_def)
  next
    case Comma_Round_Invalid
    then show ?thesis using resume by simp
  qed
qed


ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "semantic boundary response"
    @{thms comma_decade_exact_summary_unique comma_semantic_resume_unique
      comma_semantic_round_outcome_unique comma_semantic_macro_unique
      comma_semantic_round_source_weight comma_semantic_total_boundary_refines
      comma_semantic_total_boundary_defined comma_semantic_total_boundary_checked
      comma_semantic_weighted_round_first_prefix comma_semantic_weighted_macro_outcome
      comma_semantic_weighted_macro_unique comma_semantic_weighted_round_terminal
      comma_decade_exact_summary_weighted comma_semantic_macro_has_weight};
\<close>

ML \<open>
  val checked = @{thms comma_checked_summary_to_semantic};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Checked-summary compatibility uses an untrusted proof";
\<close>

end
