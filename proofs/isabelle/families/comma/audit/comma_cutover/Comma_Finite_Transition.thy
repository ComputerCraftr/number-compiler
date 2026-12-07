theory Comma_Finite_Transition
  imports Comma_Chart_Arithmetic.Comma_Chart_Arithmetic
begin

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

lemma comma_weighted_terminal_is_source:
  assumes "comma_weighted_step residue position =
      Comma_WFork terminal a delta \<or>
    comma_weighted_step residue position =
      Comma_WLandmine terminal delta"
  shows "terminal = position"
  using assms
  by (cases position)
    (auto simp: comma_weighted_step_def Let_def split: if_splits)

ML \<open>
  val checked = @{thms comma_weighted_terminal_is_source};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in finite transition";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped finite transition proof" else ();
\<close>

end
