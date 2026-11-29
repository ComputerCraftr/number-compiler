theory Comma_Symbolic_Boundary_Writer_Binding
  imports Comma_Symbolic_Source_Writer_Prefix.Comma_Symbolic_Source_Writer_Prefix
    Comma_Symbolic_Boundary_Stop_Physical.Comma_Symbolic_Boundary_Stop_Physical
    Comma_Symbolic_Boundary_Actions.Comma_Symbolic_Boundary_Actions
begin

text \<open>Bind the actual admitted boundary's typed first stop to the existing
round writer followed by its dyadic continuation. Direct terminals use the
existing sticky state; crossings use the normalized Entry receiver.\<close>

lemma comma_boundary_stop_cases:
  assumes stop: "comma_guarded_boundary_stop k r outcome = Comma_Guarded_Stop elapsed last_stop"
  shows "outcome = (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a elapsed
      | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine elapsed) \<or>
    (\<exists>x n. x \<le> 90 \<and> outcome = Comma_Round_Cross (Comma_Entry 1 1 x) \<and>
      elapsed = Suc n \<and> comma_guarded_source_action k (comma_offset_orbit x) ((r+1) mod 924) =
        Comma_Guarded_Stop n last_stop)"
proof (cases last_stop)
  case (Comma_Terminal_Fork a)
  then show ?thesis using comma_guarded_boundary_fork_cases[OF stop[unfolded Comma_Terminal_Fork]] by simp
next
  case Comma_Terminal_Landmine
  then show ?thesis using comma_guarded_boundary_landmine_cases[OF stop[unfolded Comma_Terminal_Landmine]] by simp
qed

lemma comma_dyadic_writer_typed_stop_state:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and stop: "comma_guarded_source_action k (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop n last_stop"
  shows "\<exists>pos. comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) =
    (p+n,pos,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a 0
      | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine 0))"
proof (cases last_stop)
  case (Comma_Terminal_Fork a)
  have action: "comma_guarded_source_action k (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
    using stop by (simp only: Comma_Terminal_Fork)
  have exists: "\<exists>pos. comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,pos,Some (Comma_Round_Fork a 0))"
  proof (rule comma_source_dyadic_fork_writer_exact[OF offset exponent action])
    fix terminal
    assume advance: "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,terminal,Some (Comma_Round_Fork a 0))"
      and order: "comma_large_children (comma_sector_number terminal) (p+n) (comma_chart_value (p+n) terminal) =
      [comma_boundary_value (Comma_N,a,(p+n) mod 924) (p+n),
       comma_boundary_value (Comma_Z,a,(p+n) mod 924) (p+n)]"
      and cuts: "\<And>j. j \<le> comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None) \<Longrightarrow>
      comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None)-j)
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (p+n) terminal)"
    show ?thesis by (rule exI[of _ terminal], rule advance)
  qed
  show ?thesis using exists by (simp only: Comma_Terminal_Fork comma_decade_terminal.case)
next
  case Comma_Terminal_Landmine
  have action: "comma_guarded_source_action k (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop n Comma_Terminal_Landmine"
    using stop by (simp only: Comma_Terminal_Landmine)
  have exists: "\<exists>pos. comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,pos,Some (Comma_Round_Landmine 0))"
  proof (rule comma_source_dyadic_landmine_writer_exact[OF offset exponent action])
    fix terminal
    assume advance: "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,terminal,Some (Comma_Round_Landmine 0))"
      and dead: "\<nexists>target. comma_child (comma_chart_value (p+n) terminal) target"
      and cuts: "\<And>j. j \<le> comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None) \<Longrightarrow>
      comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None)-j)
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (p+n) terminal)"
    show ?thesis by (rule exI[of _ terminal], rule advance)
  qed
  show ?thesis using exists by (simp only: Comma_Terminal_Landmine comma_decade_terminal.case)
qed

theorem comma_boundary_writer_stop_exact:
  fixes q :: comma_boundary_state
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "snd (snd q) = p mod 924"
    and stop: "comma_symbolic_boundary_action k q = Comma_Guarded_Stop elapsed last_stop"
  defines "writer \<equiv> comma_symbolic_writer_then comma_source_round_writer
    (comma_symbolic_writer_dyadic k comma_source_round_writer)"
  obtains final_p terminal delta where
    "comma_writer_advance writer (p,comma_finite_initial q,None) =
      (final_p,terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a delta
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine delta))"
    "final_p+delta = p+elapsed"
    "\<And>j. j \<le> comma_writer_duration writer (p,comma_finite_initial q,None) \<Longrightarrow>
      comma_literal_path j (comma_boundary_value q p)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) \<and>
      comma_literal_path (comma_writer_duration writer (p,comma_finite_initial q,None)-j)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) (comma_chart_value final_p terminal)"
proof -
  have round_admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  have admitted: "comma_source_writer_admitted (p,comma_finite_initial q,None)"
    using round_admitted exponent by (simp add: comma_source_writer_admitted_def)
  obtain initial_weight initial_terminal outcome where receipt:
    "comma_symbolic_round_receipt p (comma_finite_initial q) = (initial_weight,initial_terminal,outcome)"
    by (cases "comma_symbolic_round_receipt p (comma_finite_initial q)") auto
  have guarded: "comma_guarded_boundary_stop k (snd (snd q)) outcome = Comma_Guarded_Stop elapsed last_stop"
    using comma_symbolic_boundary_action_receipt[OF phase, of k] stop receipt by simp
  note alternatives = comma_boundary_stop_cases[OF guarded]
  obtain final_p terminal delta where advance:
    "comma_writer_advance writer (p,comma_finite_initial q,None) =
      (final_p,terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a delta
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine delta))"
    and terminal_phase: "final_p+delta = p+elapsed"
  proof (cases "outcome = (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a elapsed
      | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine elapsed)")
    case True
    have first: "comma_writer_advance comma_source_round_writer (p,comma_finite_initial q,None) =
      (p,initial_terminal,Some outcome)"
      using True receipt
      by (cases last_stop) (simp_all only: comma_source_round_writer_def
        comma_symbolic_writer_action.select_convs prod.case option.case comma_round_result.case
        comma_decade_terminal.case True receipt)
    have sticky_case: "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
        (p,initial_terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a elapsed
          | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine elapsed)) =
      (p,initial_terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a elapsed
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine elapsed))"
      by (rule conjunct1[OF comma_source_dyadic_writer_stopped
        [where k=k and p=p and pos=initial_terminal and j=0 and
          outcome="case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a elapsed
            | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine elapsed"]])
    have full: "comma_writer_advance writer (p,comma_finite_initial q,None) =
      (p,initial_terminal,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a elapsed
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine elapsed))"
      by (simp only: writer_def comma_symbolic_writer_then_def
        comma_symbolic_writer_action.select_convs first True sticky_case)
    show thesis by (rule that[OF full]) simp
  next
    case False
    obtain x n where offset: "x \<le> 90" and cross: "outcome = Comma_Round_Cross (Comma_Entry 1 1 x)"
      and elapsed: "elapsed = Suc n"
      and action: "comma_guarded_source_action k (comma_offset_orbit x) ((snd (snd q)+1) mod 924) =
        Comma_Guarded_Stop n last_stop"
      using alternatives False by blast
    have exact: "comma_symbolic_round_receipt p (comma_finite_initial q) =
      (initial_weight,Comma_Entry 1 1 x,Comma_Round_Cross (Comma_Entry 1 1 x))"
    proof -
      have same: "initial_terminal = Comma_Entry 1 1 x"
        by (rule comma_symbolic_cross_receipt_terminal[OF round_admitted exponent]) (simp only: receipt cross)
      show ?thesis using receipt by (simp only: cross same)
    qed
    have first: "comma_writer_advance comma_source_round_writer (p,comma_finite_initial q,None) =
      (Suc p,Comma_Entry 1 0 x,None)"
      by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
        prod.case option.case exact comma_round_result.case comma_round_delta.simps
        comma_source_continuation_base.simps Suc_eq_plus1)
    have phase_eq: "(Suc p) mod 924 = (snd (snd q)+1) mod 924"
      by (simp only: phase mod_add_left_eq Suc_eq_plus1)
    have action': "comma_guarded_source_action k (comma_offset_orbit x) ((Suc p) mod 924) =
      Comma_Guarded_Stop n last_stop" using action by (simp only: phase_eq)
    have exponent': "5 \<le> Suc p" using exponent by simp
    obtain pos where later: "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
        (Suc p,Comma_Entry 1 0 x,None) =
      (Suc p+n,pos,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a 0
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine 0))"
      using comma_dyadic_writer_typed_stop_state[OF offset exponent' action'] by blast
    have full: "comma_writer_advance writer (p,comma_finite_initial q,None) =
      (Suc p+n,pos,Some (case last_stop of Comma_Terminal_Fork a \<Rightarrow> Comma_Round_Fork a 0
        | Comma_Terminal_Landmine \<Rightarrow> Comma_Round_Landmine 0))"
      by (simp only: writer_def comma_symbolic_writer_then_def
        comma_symbolic_writer_action.select_convs first later)
    have terminal_phase: "Suc p+n+0 = p+elapsed" using elapsed by simp
    show thesis by (rule that[OF full terminal_phase])
  qed
  have sound: "comma_symbolic_writer_action_sound comma_source_writer_value
      comma_source_writer_admitted writer"
    unfolding writer_def
    by (rule comma_symbolic_writer_then_sound[OF comma_source_round_writer_sound
      comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound]])
  have initial_value: "comma_chart_value p (comma_finite_initial q) = comma_boundary_value q p"
    by (rule comma_chart_initial_refines_boundary[OF source])
  have cuts: "comma_literal_path j (comma_boundary_value q p)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) \<and>
      comma_literal_path (comma_writer_duration writer (p,comma_finite_initial q,None)-j)
        (comma_writer_point writer (p,comma_finite_initial q,None) j) (comma_chart_value final_p terminal)"
    if bound: "j \<le> comma_writer_duration writer (p,comma_finite_initial q,None)" for j
    using comma_symbolic_writer_checked_cut[OF sound admitted bound]
    by (simp only: comma_source_writer_value_def prod.case advance initial_value)
  show thesis by (rule that[OF advance terminal_phase cuts])
qed

ML \<open>
  val checked = @{thms comma_boundary_stop_cases comma_dyadic_writer_typed_stop_state
    comma_boundary_writer_stop_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary writer stop"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in boundary writer";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped boundary writer proof" else ();
\<close>

end
