theory Comma_Symbolic_Writer_Terminal
  imports Comma_Symbolic_Boundary_Writer_Unique
begin

definition comma_source_writer_terminal_consistent where
  "comma_source_writer_terminal_consistent state \<longleftrightarrow>
    (case state of (p,pos,status) \<Rightarrow> case status of None \<Rightarrow> True
      | Some result \<Rightarrow> (case result of
          Comma_Round_Fork a d \<Rightarrow> comma_finite_step (p mod 924) pos = Comma_Fork a d
        | Comma_Round_Landmine d \<Rightarrow> comma_finite_step (p mod 924) pos = Comma_Landmine d
        | _ \<Rightarrow> True))"

lemma comma_source_writer_atom_terminal_consistent:
  assumes admitted: "comma_source_writer_admitted state"
    and consistent: "comma_source_writer_terminal_consistent state"
  shows "comma_source_writer_terminal_consistent (comma_writer_advance comma_source_round_writer state)"
proof -
  obtain p pos status where state: "state = (p,pos,status)" by (cases state) auto
  have pos: "comma_round_admitted pos" using admitted
    by (simp add: state comma_source_writer_admitted_def)
  show ?thesis
  proof (cases status)
    case (Some result)
    then show ?thesis using consistent
      by (simp add: state comma_source_round_writer_def)
  next
    case None
    obtain elapsed terminal outcome where receipt:
      "comma_symbolic_round_receipt p pos = (elapsed,terminal,outcome)"
      by (cases "comma_symbolic_round_receipt p pos") auto
    note chart = comma_symbolic_round_terminal_chart[OF pos, of p]
    show ?thesis using chart
      by (cases outcome; simp add: state None receipt comma_source_round_writer_def
          comma_source_writer_terminal_consistent_def)
  qed
qed

lemma comma_source_writer_dyadic_terminal_consistent:
  assumes admitted: "comma_source_writer_admitted state"
    and consistent: "comma_source_writer_terminal_consistent state"
  shows "comma_source_writer_terminal_consistent
    (comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer) state)"
  using admitted consistent
proof (induction k arbitrary: state)
  case 0
  then show ?case by (simp only: comma_symbolic_writer_dyadic.simps
    comma_source_writer_atom_terminal_consistent)
next
  case (Suc k)
  let ?half = "comma_symbolic_writer_dyadic k comma_source_round_writer"
  let ?middle = "comma_writer_advance ?half state"
  have sound: "comma_symbolic_writer_action_sound comma_source_writer_value comma_source_writer_admitted ?half"
    by (rule comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound])
  have admitted_middle: "comma_source_writer_admitted ?middle"
    using sound Suc.prems(1) by (auto simp only: comma_symbolic_writer_action_sound_def)
  have consistent_middle: "comma_source_writer_terminal_consistent ?middle"
    by (rule Suc.IH[OF Suc.prems])
  show ?case using Suc.IH[OF admitted_middle consistent_middle]
    by (simp only: comma_symbolic_writer_dyadic.simps Let_def comma_symbolic_writer_then_def
      comma_symbolic_writer_action.select_convs)
qed

theorem comma_boundary_writer_terminal_consistent:
  fixes k :: nat
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
  defines "writer \<equiv> comma_symbolic_writer_then comma_source_round_writer
    (comma_symbolic_writer_dyadic k comma_source_round_writer)"
  shows "comma_source_writer_terminal_consistent
    (comma_writer_advance writer (p,comma_finite_initial q,None))"
proof -
  have round_admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  have admitted: "comma_source_writer_admitted (p,comma_finite_initial q,None)"
    using round_admitted exponent by (simp add: comma_source_writer_admitted_def)
  have consistent: "comma_source_writer_terminal_consistent (p,comma_finite_initial q,None)"
    by (simp add: comma_source_writer_terminal_consistent_def)
  have first_admitted: "comma_source_writer_admitted
      (comma_writer_advance comma_source_round_writer (p,comma_finite_initial q,None))"
    using comma_source_round_writer_sound admitted
    by (auto simp only: comma_symbolic_writer_action_sound_def)
  have first_consistent: "comma_source_writer_terminal_consistent
      (comma_writer_advance comma_source_round_writer (p,comma_finite_initial q,None))"
    by (rule comma_source_writer_atom_terminal_consistent[OF admitted consistent])
  show ?thesis using comma_source_writer_dyadic_terminal_consistent[OF first_admitted first_consistent]
    by (simp only: writer_def comma_symbolic_writer_then_def comma_symbolic_writer_action.select_convs)
qed

lemma comma_writer_terminal_chart_children:
  assumes admitted: "comma_round_admitted terminal" and exponent: "5 \<le> p"
    and step: "comma_finite_step (p mod 924) terminal = Comma_Fork a delta"
  shows "comma_child (comma_chart_value p terminal) v \<longleftrightarrow>
    (v = comma_near_boundary a (p+delta) \<or> v = comma_zero_boundary a (p+delta))"
proof -
  obtain f delta' h where terminal: "terminal = Comma_Near f delta' h"
    using step by (cases terminal) (auto simp: comma_entry_control_formula split: if_splits)
  have extent: "delta' = delta"
    using step terminal by (auto simp: comma_near_control_formula Let_def split: if_splits)
  have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
    using admitted terminal by simp_all
  have sector: "comma_sector f (p+delta) (comma_chart_value p terminal)"
    using comma_near_chart_checked_sector[OF bounds(1,2) exponent bounds(3,4), of delta]
      terminal extent by simp
  have exp: "2 \<le> p+delta" using exponent by simp
  have chart: "comma_chart_value p terminal = comma_chart_value p (Comma_Near f delta h)"
    using terminal extent by simp
  have fork: "comma_finite_step (p mod 924) (Comma_Near f delta h) = Comma_Fork a delta"
    using step terminal extent by simp
  have children: "comma_large_children f (p+delta) (comma_chart_value p terminal) =
      [comma_near_boundary a (p+delta), comma_zero_boundary a (p+delta)]"
    by (rule comma_near_chart_fork(3)[OF sector exp refl chart fork])
  show ?thesis using comma_large_children_complete[OF sector exp, of v] children by simp
qed

lemma comma_writer_terminal_chart_landmine:
  assumes admitted: "comma_round_admitted terminal" and exponent: "5 \<le> p"
    and step: "comma_finite_step (p mod 924) terminal = Comma_Landmine delta"
  shows "\<nexists>v. comma_child (comma_chart_value p terminal) v"
proof -
  obtain f delta' h where terminal: "terminal = Comma_Near f delta' h"
    using step by (cases terminal) (auto simp: comma_entry_control_formula split: if_splits)
  have extent: "delta' = delta"
    using step terminal by (auto simp: comma_near_control_formula Let_def split: if_splits)
  have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
    using admitted terminal by simp_all
  have sector: "comma_sector f (p+delta) (comma_chart_value p terminal)"
    using comma_near_chart_checked_sector[OF bounds(1,2) exponent bounds(3,4), of delta]
      terminal extent by simp
  have exp: "2 \<le> p+delta" using exponent by simp
  have chart: "comma_chart_value p terminal = comma_chart_value p (Comma_Near f delta h)"
    using terminal extent by simp
  have landmine: "comma_finite_step (p mod 924) (Comma_Near f delta h) = Comma_Landmine delta"
    using step terminal extent by simp
  show ?thesis by (rule comma_near_chart_landmine(2)[OF sector exp refl chart landmine])
qed

theorem comma_boundary_writer_exact_terminal_children:
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and advance: "comma_writer_advance (comma_symbolic_writer_then comma_source_round_writer
      (comma_symbolic_writer_dyadic k comma_source_round_writer)) (p,comma_finite_initial q,None) =
      (final_p,terminal,Some outcome)"
  shows "(\<forall>a d. outcome = Comma_Round_Fork a d \<longrightarrow>
      (\<forall>v. comma_child (comma_chart_value final_p terminal) v \<longleftrightarrow>
        v = comma_near_boundary a (final_p+d) \<or> v = comma_zero_boundary a (final_p+d))) \<and>
    (\<forall>d. outcome = Comma_Round_Landmine d \<longrightarrow>
      (\<nexists>v. comma_child (comma_chart_value final_p terminal) v))"
proof -
  let ?writer = "comma_symbolic_writer_then comma_source_round_writer
    (comma_symbolic_writer_dyadic k comma_source_round_writer)"
  have round_admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  have initial: "comma_source_writer_admitted (p,comma_finite_initial q,None)"
    using round_admitted exponent by (simp add: comma_source_writer_admitted_def)
  have sound: "comma_symbolic_writer_action_sound comma_source_writer_value comma_source_writer_admitted ?writer"
    by (rule comma_symbolic_writer_then_sound[OF comma_source_round_writer_sound
      comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound]])
  have final: "comma_source_writer_admitted (final_p,terminal,Some outcome)"
    using sound initial advance by (auto simp only: comma_symbolic_writer_action_sound_def)
  have final_p: "5 \<le> final_p" and terminal: "comma_round_admitted terminal"
    using final by (simp_all add: comma_source_writer_admitted_def)
  have consistent: "comma_source_writer_terminal_consistent (final_p,terminal,Some outcome)"
    using comma_boundary_writer_terminal_consistent[where k=k, OF source exponent] advance by simp
  have fork: "comma_finite_step (final_p mod 924) terminal = Comma_Fork a d"
    if "outcome = Comma_Round_Fork a d" for a d
    using consistent that by (simp add: comma_source_writer_terminal_consistent_def)
  have landmine: "comma_finite_step (final_p mod 924) terminal = Comma_Landmine d"
    if "outcome = Comma_Round_Landmine d" for d
    using consistent that by (simp add: comma_source_writer_terminal_consistent_def)
  show ?thesis using comma_writer_terminal_chart_children[OF terminal final_p]
      comma_writer_terminal_chart_landmine[OF terminal final_p] fork landmine by blast
qed

ML \<open>
  val checked = @{thms comma_source_writer_atom_terminal_consistent
    comma_source_writer_dyadic_terminal_consistent comma_boundary_writer_terminal_consistent
    comma_writer_terminal_chart_children comma_writer_terminal_chart_landmine
    comma_boundary_writer_exact_terminal_children};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Writer terminal consistency" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Writer terminal consistency"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
