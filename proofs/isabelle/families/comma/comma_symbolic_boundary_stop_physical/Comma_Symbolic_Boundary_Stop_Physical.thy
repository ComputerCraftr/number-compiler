theory Comma_Symbolic_Boundary_Stop_Physical
  imports Comma_Symbolic_Boundary_Terminal_Physical.Comma_Symbolic_Boundary_Terminal_Physical
    Comma_Symbolic_Boundary_Round_Guards.Comma_Symbolic_Boundary_Round_Guards
begin

text \<open>Bind the checked boundary stop to the actual admitted source round.
The elapsed stop is an exponent shift, not a physical step count. Both direct
terminal and crossing-then-dyadic cases preserve that distinction.\<close>

lemma comma_guarded_boundary_fork_cases:
  assumes "comma_guarded_boundary_stop k r outcome = Comma_Guarded_Stop elapsed (Comma_Terminal_Fork a)"
  shows "outcome = Comma_Round_Fork a elapsed \<or>
    (\<exists>x n. x \<le> 90 \<and> outcome = Comma_Round_Cross (Comma_Entry 1 1 x) \<and>
      elapsed = Suc n \<and> comma_guarded_source_action k (comma_offset_orbit x) ((r+1) mod 924) =
        Comma_Guarded_Stop n (Comma_Terminal_Fork a))"
proof (cases outcome)
  case (Comma_Round_Cross position)
  then show ?thesis using assms
    by (cases position) (auto split: comma_guarded_decade.splits if_splits)
qed (use assms in \<open>auto\<close>)

lemma comma_guarded_boundary_landmine_cases:
  assumes "comma_guarded_boundary_stop k r outcome = Comma_Guarded_Stop elapsed Comma_Terminal_Landmine"
  shows "outcome = Comma_Round_Landmine elapsed \<or>
    (\<exists>x n. x \<le> 90 \<and> outcome = Comma_Round_Cross (Comma_Entry 1 1 x) \<and>
      elapsed = Suc n \<and> comma_guarded_source_action k (comma_offset_orbit x) ((r+1) mod 924) =
        Comma_Guarded_Stop n Comma_Terminal_Landmine)"
proof (cases outcome)
  case (Comma_Round_Cross position)
  then show ?thesis using assms
    by (cases position) (auto split: comma_guarded_decade.splits if_splits)
qed (use assms in \<open>auto\<close>)

lemma comma_symbolic_round_fork_terminal_sector:
  assumes exponent: "5 \<le> p" and source: "comma_round_admitted source"
    and receipt: "comma_symbolic_round_receipt p source = (elapsed,terminal,Comma_Round_Fork a delta)"
  shows "comma_sector (comma_sector_number terminal) (p+delta) (comma_chart_value p terminal)"
proof -
  have admitted: "comma_round_admitted terminal"
    and fork: "comma_finite_step (p mod 924) terminal = Comma_Fork a delta"
    using comma_symbolic_round_terminal_chart[OF source, of p] receipt by simp_all
  obtain f delta' h where terminal: "terminal = Comma_Near f delta' h"
    using fork by (cases terminal) (auto simp: comma_entry_control_formula split: if_splits)
  have extent: "delta' = delta"
    using fork terminal by (auto simp: comma_near_control_formula Let_def split: if_splits)
  have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
    using admitted terminal by simp_all
  show ?thesis
    using comma_near_chart_checked_sector[OF bounds(1,2) exponent bounds(3,4), of delta]
      terminal extent by simp
qed

theorem comma_boundary_stop_fork_physical:
  fixes q :: comma_boundary_state
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "snd (snd q) = p mod 924"
    and receipt: "comma_symbolic_round_receipt p (comma_finite_initial q) = (initial_weight,initial_terminal,outcome)"
    and stop: "comma_guarded_boundary_stop k (snd (snd q)) outcome =
      Comma_Guarded_Stop elapsed (Comma_Terminal_Fork a)"
  obtains weight terminal_value sector where
    "comma_literal_path weight (comma_boundary_value q p) terminal_value"
    "comma_sector sector (p+elapsed) terminal_value"
    "comma_large_children sector (p+elapsed) terminal_value =
      [comma_boundary_value (Comma_N,a,(p+elapsed) mod 924) (p+elapsed),
       comma_boundary_value (Comma_Z,a,(p+elapsed) mod 924) (p+elapsed)]"
proof -
  note cases = comma_guarded_boundary_fork_cases[OF stop]
  show thesis
  proof (cases "outcome = Comma_Round_Fork a elapsed")
    case True
    have exact: "comma_symbolic_round_receipt p (comma_finite_initial q) =
        (initial_weight,initial_terminal,Comma_Round_Fork a elapsed)"
      using receipt by (simp only: True)
    note physical = comma_boundary_round_fork_physical[OF source exponent exact]
    have admitted: "comma_round_admitted (comma_finite_initial q)"
      using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
    have sector: "comma_sector (comma_sector_number initial_terminal) (p+elapsed)
        (comma_chart_value p initial_terminal)"
      by (rule comma_symbolic_round_fork_terminal_sector[OF exponent admitted exact])
    show thesis by (rule that[OF physical(1) sector physical(2)])
  next
    case False
    obtain x n where offset: "x \<le> 90" and cross: "outcome = Comma_Round_Cross (Comma_Entry 1 1 x)"
      and elapsed: "elapsed = Suc n"
      and action: "comma_guarded_source_action k (comma_offset_orbit x) ((snd (snd q)+1) mod 924) =
        Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
      using cases False by blast
    have crossing: "comma_symbolic_round_receipt p (comma_finite_initial q) =
        (initial_weight,Comma_Entry 1 1 x,Comma_Round_Cross (Comma_Entry 1 1 x))"
    proof -
      have admitted: "comma_round_admitted (comma_finite_initial q)"
        using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
      have same: "initial_terminal = Comma_Entry 1 1 x"
        by (rule comma_symbolic_cross_receipt_terminal[OF admitted exponent]) (simp only: receipt cross)
      show ?thesis using receipt by (simp only: cross same)
    qed
    show thesis
    proof (rule comma_boundary_dyadic_fork_physical[OF source exponent phase offset crossing action])
      fix y prefix_weight terminal_weight terminal
      assume
        span: "n < 2^k" and y: "y \<le> 90"
      and prefix_path: "comma_literal_path (initial_weight+prefix_weight) (comma_boundary_value q p)
        (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
      and terminal_receipt: "comma_symbolic_round_receipt (Suc p+n) (Comma_Entry 1 0 y) =
        (terminal_weight,terminal,Comma_Round_Fork a 0)"
      and path: "comma_literal_path (initial_weight+prefix_weight+terminal_weight) (comma_boundary_value q p)
        (comma_chart_value (Suc p+n) terminal)"
      and order: "comma_large_children (comma_sector_number terminal) (Suc p+n) (comma_chart_value (Suc p+n) terminal) =
        [comma_boundary_value (Comma_N,a,(Suc p+n) mod 924) (Suc p+n),
         comma_boundary_value (Comma_Z,a,(Suc p+n) mod 924) (Suc p+n)]"
      and cuts: "\<And>j. j \<le> terminal_weight \<Longrightarrow>
        comma_literal_path j (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))
          (comma_symbolic_round_point (Suc p+n) (Comma_Entry 1 0 y) j) \<and>
        comma_literal_path (terminal_weight-j)
          (comma_symbolic_round_point (Suc p+n) (Comma_Entry 1 0 y) j)
          (comma_chart_value (Suc p+n) terminal)"
      have exp_eq: "Suc p+n = p+elapsed" using elapsed by simp
      have exponent': "5 \<le> Suc p+n" using exponent by simp
      have entry_admitted: "comma_round_admitted (Comma_Entry 1 0 y)" using y by simp
      have sector: "comma_sector (comma_sector_number terminal) (p+elapsed)
          (comma_chart_value (Suc p+n) terminal)"
        using comma_symbolic_round_fork_terminal_sector[OF exponent' entry_admitted terminal_receipt]
        by (simp only: add_0_right exp_eq)
      have order': "comma_large_children (comma_sector_number terminal) (p+elapsed)
          (comma_chart_value (Suc p+n) terminal) =
        [comma_boundary_value (Comma_N,a,(p+elapsed) mod 924) (p+elapsed),
         comma_boundary_value (Comma_Z,a,(p+elapsed) mod 924) (p+elapsed)]"
        using order by (simp only: exp_eq)
      show thesis by (rule that[OF path sector order'])
    qed
  qed
qed

theorem comma_boundary_stop_landmine_physical:
  fixes q :: comma_boundary_state
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "snd (snd q) = p mod 924"
    and receipt: "comma_symbolic_round_receipt p (comma_finite_initial q) = (initial_weight,initial_terminal,outcome)"
    and stop: "comma_guarded_boundary_stop k (snd (snd q)) outcome =
      Comma_Guarded_Stop elapsed Comma_Terminal_Landmine"
  obtains weight terminal_value where
    "comma_literal_path weight (comma_boundary_value q p) terminal_value"
    "\<nexists>target. comma_child terminal_value target"
proof -
  note cases = comma_guarded_boundary_landmine_cases[OF stop]
  show thesis
  proof (cases "outcome = Comma_Round_Landmine elapsed")
    case True
    have exact: "comma_symbolic_round_receipt p (comma_finite_initial q) =
        (initial_weight,initial_terminal,Comma_Round_Landmine elapsed)"
      using receipt by (simp only: True)
    note physical = comma_boundary_round_landmine_physical[OF source exponent exact]
    show thesis by (rule that[OF physical])
  next
    case False
    obtain x n where offset: "x \<le> 90" and cross: "outcome = Comma_Round_Cross (Comma_Entry 1 1 x)"
      and elapsed: "elapsed = Suc n"
      and action: "comma_guarded_source_action k (comma_offset_orbit x) ((snd (snd q)+1) mod 924) =
        Comma_Guarded_Stop n Comma_Terminal_Landmine"
      using cases False by blast
    have crossing: "comma_symbolic_round_receipt p (comma_finite_initial q) =
        (initial_weight,Comma_Entry 1 1 x,Comma_Round_Cross (Comma_Entry 1 1 x))"
    proof -
      have admitted: "comma_round_admitted (comma_finite_initial q)"
        using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
      have same: "initial_terminal = Comma_Entry 1 1 x"
        by (rule comma_symbolic_cross_receipt_terminal[OF admitted exponent]) (simp only: receipt cross)
      show ?thesis using receipt by (simp only: cross same)
    qed
    show thesis
    proof (rule comma_boundary_dyadic_landmine_physical[OF source exponent phase offset crossing action])
      fix y prefix_weight terminal_weight terminal
      assume
        span: "n < 2^k" and y: "y \<le> 90"
      and prefix_path: "comma_literal_path (initial_weight+prefix_weight) (comma_boundary_value q p)
        (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
      and terminal_receipt: "comma_symbolic_round_receipt (Suc p+n) (Comma_Entry 1 0 y) =
        (terminal_weight,terminal,Comma_Round_Landmine 0)"
      and path: "comma_literal_path (initial_weight+prefix_weight+terminal_weight) (comma_boundary_value q p)
        (comma_chart_value (Suc p+n) terminal)"
      and dead: "\<nexists>target. comma_child (comma_chart_value (Suc p+n) terminal) target"
      show thesis by (rule that[OF path dead])
    qed
  qed
qed

ML \<open>
  val checked = @{thms comma_guarded_boundary_fork_cases comma_guarded_boundary_landmine_cases
    comma_symbolic_round_fork_terminal_sector
    comma_boundary_stop_fork_physical comma_boundary_stop_landmine_physical};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary physical stop"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in boundary physical stop";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped boundary physical stop proof" else ();
\<close>

end
