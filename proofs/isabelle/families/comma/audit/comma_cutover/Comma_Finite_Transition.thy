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

lemma comma_weighted_terminal_is_source:
  assumes "comma_weighted_step residue position =
      Comma_WFork terminal a delta \<or>
    comma_weighted_step residue position =
      Comma_WLandmine terminal delta"
  shows "terminal = position"
  using assms
  by (cases position)
    (auto simp: comma_weighted_step_def Let_def split: if_splits)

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

ML \<open>
  val checked = @{thms comma_finite_run_nat comma_finite_run_more
    comma_finite_trace_ok_sound comma_weighted_terminal_is_source};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in finite macro";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped finite macro proof" else ();
\<close>

end
