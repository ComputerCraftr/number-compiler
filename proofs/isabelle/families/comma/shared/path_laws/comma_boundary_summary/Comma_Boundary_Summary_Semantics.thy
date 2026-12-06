theory Comma_Boundary_Summary_Semantics
  imports Comma_Decade_Residual_Core.Comma_Decade_Residual_Core
begin

fun comma_decade_summary_resume ::
  "(comma_decade_state \<Rightarrow> nat) \<Rightarrow>
   (comma_decade_state \<Rightarrow> comma_decade_terminal) \<Rightarrow>
   nat \<Rightarrow> comma_round_result \<Rightarrow> comma_finite_outcome option" where
  "comma_decade_summary_resume height terminal r (Comma_Round_Fork a d)=Some (Comma_Fork_At a d)"
| "comma_decade_summary_resume height terminal r (Comma_Round_Landmine d)=Some (Comma_Landmine_At d)"
| "comma_decade_summary_resume height terminal r (Comma_Round_Cross (Comma_Entry f d x))=
    (let s=Comma_Decade ((r+d) mod 924) x in
      if f=1 \<and> comma_decade_admitted s then
        Some (comma_summary_outcome (height s+d) (terminal s)) else None)"
| "comma_decade_summary_resume height terminal r (Comma_Round_Cross (Comma_Near f d h))=None"
| "comma_decade_summary_resume height terminal r Comma_Round_Invalid=None"

definition comma_boundary_summary_semantics ::
  "comma_boundary_state \<Rightarrow> comma_finite_outcome \<Rightarrow> bool" where
  "comma_boundary_summary_semantics q outcome =
    (case q of (kind,a,r) \<Rightarrow>
      if \<not> comma_boundary_valid q then False else
      (case comma_round_close r (comma_finite_initial q) of
        (n,t,Comma_Round_Fork b d) \<Rightarrow> outcome=Comma_Fork_At b d
      | (n,t,Comma_Round_Landmine d) \<Rightarrow> outcome=Comma_Landmine_At d
      | (n,t,Comma_Round_Cross (Comma_Entry f d x)) \<Rightarrow>
          (let s=Comma_Decade ((r+d) mod 924) x in
            f=1 \<and> comma_decade_admitted s \<and>
            (\<exists>h tau. comma_decade_exact_summary s h tau \<and>
              outcome=comma_summary_outcome (h+d) tau))
      | (n,t,Comma_Round_Cross (Comma_Near f d h)) \<Rightarrow> False
      | (n,t,Comma_Round_Invalid) \<Rightarrow> False))"


lemma comma_boundary_summary_semantics_valid:
  assumes "comma_boundary_summary_semantics q outcome"
  shows "comma_boundary_valid q"
  using assms by (cases q; auto simp: comma_boundary_summary_semantics_def split: prod.splits if_splits)

ML \<open>
  val _ = if null (Thm_Deps.all_oracles @{thms comma_boundary_summary_semantics_valid})
    then () else error "Semantic boundary admission depends on an oracle";
\<close>

end
