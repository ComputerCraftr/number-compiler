theory Comma_Finite_Transition
  imports Comma_Chart_Arithmetic.Comma_Chart_Arithmetic
begin

text \<open>The bounded macro interface is retained for the finite reference
consumers. Source-owned compositions import the chart arithmetic directly.\<close>

fun comma_finite_run ::
  "nat \<Rightarrow> nat \<Rightarrow> comma_finite_position \<Rightarrow>
    comma_finite_outcome option" where
  "comma_finite_run 0 residue position = None"
| "comma_finite_run (Suc fuel) residue position =
    (case comma_finite_step residue position of
      Comma_Next next \<Rightarrow> comma_finite_run fuel residue next
    | Comma_Fork a delta \<Rightarrow> Some (Comma_Fork_At a delta)
    | Comma_Landmine delta \<Rightarrow> Some (Comma_Landmine_At delta)
    | Comma_Invalid \<Rightarrow> None)"

lemma comma_finite_run_nat:
  "comma_finite_run n residue position =
    (if n = 0 then None else
      case comma_finite_step residue position of
        Comma_Next next \<Rightarrow>
          comma_finite_run (n - 1) residue next
      | Comma_Fork a delta \<Rightarrow> Some (Comma_Fork_At a delta)
      | Comma_Landmine delta \<Rightarrow> Some (Comma_Landmine_At delta)
      | Comma_Invalid \<Rightarrow> None)"
  by (cases n; cases "comma_finite_step residue position")
    (simp_all add: diff_Suc_1)

lemma comma_finite_run_more:
  assumes "comma_finite_run fuel residue position = Some outcome"
  shows "comma_finite_run (fuel + extra) residue position = Some outcome"
  using assms
proof (induction fuel arbitrary: position)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  then show ?case
    by (cases "comma_finite_step residue position") auto
qed

fun comma_finite_trace_ok ::
  "nat \<Rightarrow> comma_finite_position list \<Rightarrow>
    comma_finite_outcome \<Rightarrow> bool" where
  "comma_finite_trace_ok residue [] outcome = False"
| "comma_finite_trace_ok residue [position] outcome =
    (case comma_finite_step residue position of
      Comma_Fork a delta \<Rightarrow> outcome = Comma_Fork_At a delta
    | Comma_Landmine delta \<Rightarrow> outcome = Comma_Landmine_At delta
    | _ \<Rightarrow> False)"
| "comma_finite_trace_ok residue (position # next # rest) outcome =
    (comma_finite_step residue position = Comma_Next next \<and>
      comma_finite_trace_ok residue (next # rest) outcome)"

lemma comma_finite_trace_ok_sound:
  assumes "comma_finite_trace_ok residue positions outcome"
  shows "positions \<noteq> [] \<and>
    comma_finite_run (length positions) residue (hd positions) = Some outcome"
  using assms
proof (induction positions)
  case Nil
  then show ?case by simp
next
  case (Cons position tail)
  note ih = Cons.IH
  note prems = Cons.prems
  show ?case
  proof (cases tail)
    case Nil
    then show ?thesis
      using prems
      by (cases "comma_finite_step residue position") auto
  next
    case (Cons tail_head tail_rest)
    have step: "comma_finite_step residue position = Comma_Next tail_head"
      using prems Cons by simp
    have valid: "comma_finite_trace_ok residue
      (tail_head # tail_rest) outcome"
      using prems Cons by simp
    have suffix: "comma_finite_run
      (length (tail_head # tail_rest)) residue tail_head =
      Some outcome"
      using ih valid Cons by simp
    show ?thesis using step suffix Cons by simp
  qed
qed

fun comma_finite_weighted_run ::
  "nat \<Rightarrow> nat \<Rightarrow> comma_finite_position \<Rightarrow>
    (comma_finite_outcome \<times> nat \<times> comma_finite_position) option" where
  "comma_finite_weighted_run 0 p position = None"
| "comma_finite_weighted_run (Suc fuel) p position =
    (case comma_weighted_step (p mod 924) position of
      Comma_WNext next local_weight \<Rightarrow>
        (case comma_finite_weighted_run fuel p next of
          None \<Rightarrow> None
        | Some (outcome,weight,terminal) \<Rightarrow>
            Some (outcome,
              comma_chart_weight_value p local_weight + weight,terminal))
    | Comma_WFork terminal a delta \<Rightarrow>
        Some (Comma_Fork_At a delta,0,terminal)
    | Comma_WLandmine terminal delta \<Rightarrow>
        Some (Comma_Landmine_At delta,0,terminal)
    | Comma_WInvalid \<Rightarrow> None)"

lemma comma_finite_weighted_erasure:
  "map_option fst (comma_finite_weighted_run fuel p position) =
    comma_finite_run fuel (p mod 924) position"
proof (induction fuel arbitrary: position)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "comma_weighted_step (p mod 924) position")
    case (Comma_WNext successor step_weight)
    then show ?thesis
      using Suc.IH[of successor]
      by (cases "comma_finite_weighted_run fuel p successor")
        (auto simp: comma_finite_step_def)
  qed (auto simp: comma_finite_step_def)
qed

lemma comma_weighted_terminal_is_source:
  assumes "comma_weighted_step residue position =
      Comma_WFork terminal a delta \<or>
    comma_weighted_step residue position =
      Comma_WLandmine terminal delta"
  shows "terminal = position"
  using assms
  by (cases position)
    (auto simp: comma_weighted_step_def Let_def split: if_splits)

lemma comma_finite_weighted_terminal:
  assumes run: "comma_finite_weighted_run fuel p position =
    Some (outcome,weight,terminal)"
  shows "(\<exists>a delta. outcome = Comma_Fork_At a delta \<and>
      comma_finite_step (p mod 924) terminal = Comma_Fork a delta) \<or>
    (\<exists>delta. outcome = Comma_Landmine_At delta \<and>
      comma_finite_step (p mod 924) terminal = Comma_Landmine delta)"
  using run
proof (induction fuel arbitrary: position weight)
  case 0
  then show ?case by simp
next
  case (Suc fuel)
  show ?case
  proof (cases "comma_weighted_step (p mod 924) position")
    case (Comma_WNext successor step_weight)
    have equation: "comma_finite_weighted_run (Suc fuel) p position =
      (case comma_finite_weighted_run fuel p successor of
        None \<Rightarrow> None
      | Some (tail_out,tail_count,tail_terminal) \<Rightarrow>
          Some (tail_out,
            comma_chart_weight_value p step_weight + tail_count,
            tail_terminal))"
      using Comma_WNext
      by (simp del: comma_weighted_step_def)
    obtain result where result:
      "comma_finite_weighted_run fuel p successor = Some result"
      using Suc.prems equation
      by (cases "comma_finite_weighted_run fuel p successor")
        (simp_all del: comma_weighted_step_def)
    obtain tail_out tail_count tail_terminal where triple:
      "result = (tail_out,tail_count,tail_terminal)"
      by (cases result) auto
    have tail: "comma_finite_weighted_run fuel p successor =
      Some (tail_out,tail_count,tail_terminal)"
      using result triple by simp
    have coordinates: "outcome = tail_out"
      "terminal = tail_terminal"
      using Suc.prems equation tail by simp_all
    have tail_fixed:
      "comma_finite_weighted_run fuel p successor =
        Some (outcome,tail_count,terminal)"
      using tail coordinates by simp
    have property:
      "(\<exists>a delta. outcome = Comma_Fork_At a delta \<and>
          comma_finite_step (p mod 924) terminal =
            Comma_Fork a delta) \<or>
        (\<exists>delta. outcome = Comma_Landmine_At delta \<and>
          comma_finite_step (p mod 924) terminal =
            Comma_Landmine delta)"
      using Suc.IH[OF tail_fixed] .
    show ?thesis using property .
  next
    case (Comma_WFork terminal a delta)
    have "terminal = position"
      using comma_weighted_terminal_is_source[of "p mod 924"
        position terminal a delta] Comma_WFork by simp
    then show ?thesis using Suc.prems Comma_WFork
      by (simp add: comma_finite_step_def
        del: comma_weighted_step_def)
  next
    case (Comma_WLandmine terminal delta)
    have "terminal = position"
      using comma_weighted_terminal_is_source[of "p mod 924"
        position terminal 0 delta] Comma_WLandmine by simp
    then show ?thesis using Suc.prems Comma_WLandmine
      by (simp add: comma_finite_step_def
        del: comma_weighted_step_def)
  next
    case Comma_WInvalid
    then show ?thesis using Suc.prems
      by (simp del: comma_weighted_step_def)
  qed
qed

definition comma_finite_macro ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    comma_finite_outcome option" where
  "comma_finite_macro fuel q =
    (case q of (kind,a,r) \<Rightarrow>
      if \<not> comma_boundary_valid q then None
      else comma_finite_run fuel r (comma_finite_initial q))"

definition comma_finite_children ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    comma_boundary_state list option" where
  "comma_finite_children fuel q =
    (case q of (kind,a,r) \<Rightarrow>
      case comma_finite_macro fuel q of
        None \<Rightarrow> None
      | Some (Comma_Landmine_At delta) \<Rightarrow> Some []
      | Some (Comma_Fork_At a' delta) \<Rightarrow>
          Some [(Comma_N,a',(r + delta) mod 924),
                (Comma_Z,a',(r + delta) mod 924)])"

definition comma_finite_weighted_macro ::
  "nat \<Rightarrow> nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    (comma_finite_outcome \<times> nat \<times> comma_finite_position) option" where
  "comma_finite_weighted_macro fuel p q =
    (if p < 5 \<or> \<not> comma_boundary_valid q \<or>
        p mod 924 \<noteq> snd (snd q)
     then None
     else comma_finite_weighted_run fuel p (comma_finite_initial q))"

lemma comma_finite_weighted_macro_erasure:
  assumes "5 \<le> p" "p mod 924 = snd (snd q)"
  shows "map_option fst (comma_finite_weighted_macro fuel p q) =
    comma_finite_macro fuel q"
  using assms comma_finite_weighted_erasure[of fuel p "comma_finite_initial q"]
  by (cases q) (simp add: comma_finite_weighted_macro_def
    comma_finite_macro_def)

ML \<open>
  val checked = @{thms comma_finite_run_nat comma_finite_run_more
    comma_finite_trace_ok_sound comma_finite_weighted_erasure
    comma_weighted_terminal_is_source comma_finite_weighted_terminal
    comma_finite_weighted_macro_erasure};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in finite macro";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped finite macro proof" else ();
\<close>

end
