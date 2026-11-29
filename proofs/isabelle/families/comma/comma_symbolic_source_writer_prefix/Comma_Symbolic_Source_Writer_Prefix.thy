theory Comma_Symbolic_Source_Writer_Prefix
  imports Comma_Symbolic_Source_Writer_Atom.Comma_Symbolic_Source_Writer_Atom
begin

text \<open>The existing typed Live prefix selects the same normalized source
writer state. This is a proof relation over the existing action, not an
occurrence list or a new runtime state key.\<close>

theorem comma_guarded_source_prefix_writer_state:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and prefix: "comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some target"
  obtains y where "y \<le> 90" "comma_offset_orbit y = target"
    "(comma_writer_advance comma_source_round_writer ^^ n) (p,Comma_Entry 1 0 x,None) =
      (p+n,Comma_Entry 1 0 y,None)"
proof -
  have state: "\<exists>y. y \<le> 90 \<and> comma_offset_orbit y = target \<and>
      (comma_writer_advance comma_source_round_writer ^^ n) (p,Comma_Entry 1 0 x,None) =
        (p+n,Comma_Entry 1 0 y,None)"
    using offset exponent prefix
  proof (induction n arbitrary: p x target)
    case 0
    then show ?case by (intro exI[of _ x]) simp
  next
    case (Suc n)
    obtain cid where action:
      "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924) = Comma_Guarded_Live cid"
      and later: "comma_guarded_source_prefix n cid (((p mod 924)+1) mod 924) = Some target"
      using Suc.prems(3)
      by (cases "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924)")
        (auto simp only: comma_guarded_source_prefix.simps comma_guarded_decade.case option.distinct)
    obtain y elapsed where y: "y \<le> 90" and orbit: "comma_offset_orbit y = cid"
      and advance: "comma_writer_advance comma_source_round_writer (p,Comma_Entry 1 0 x,None) =
        (Suc p,Comma_Entry 1 0 y,None)"
      using comma_source_writer_live_atom_exact[OF Suc.prems(1,2) action] by blast
    have phase_eq: "((p mod 924)+1) mod 924 = (Suc p) mod 924"
      by (simp only: Suc_eq_plus1 mod_add_left_eq)
    have later': "comma_guarded_source_prefix n (comma_offset_orbit y) ((Suc p) mod 924) = Some target"
      using later by (simp only: orbit phase_eq)
    have exponent': "5 \<le> Suc p" using Suc.prems(2) by simp
    obtain z where z: "z \<le> 90" and zclass: "comma_offset_orbit z = target"
      and tail: "(comma_writer_advance comma_source_round_writer ^^ n) (Suc p,Comma_Entry 1 0 y,None) =
        (Suc p+n,Comma_Entry 1 0 z,None)"
      using Suc.IH[OF y exponent' later'] by blast
    have full: "(comma_writer_advance comma_source_round_writer ^^ Suc n) (p,Comma_Entry 1 0 x,None) =
        (p+Suc n,Comma_Entry 1 0 z,None)"
      using tail by (simp only: funpow_Suc_right comp_apply advance add_Suc add_Suc_right)
    show ?case using z zclass full by blast
  qed
  then show thesis by (auto intro: that)
qed

lemma comma_source_writer_stopped_funpow:
  "(comma_writer_advance comma_source_round_writer ^^ n) (p,pos,Some outcome) = (p,pos,Some outcome)"
  by (induction n) (simp_all add: funpow_Suc_right comma_source_round_writer_stopped)

lemma comma_source_dyadic_writer_after_stop:
  assumes prefix: "(comma_writer_advance comma_source_round_writer ^^ n) initial = before_stop"
    and stop: "comma_writer_advance comma_source_round_writer before_stop = (p,pos,Some outcome)"
    and span: "n < 2^k"
  shows "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer) initial =
    (p,pos,Some outcome)"
proof -
  have reached: "(comma_writer_advance comma_source_round_writer ^^ Suc n) initial = (p,pos,Some outcome)"
    by (simp only: funpow.simps(2) comp_apply prefix stop)
  have size: "2^k = (2^k-Suc n) + Suc n" using span by arith
  have joined: "(comma_writer_advance comma_source_round_writer ^^ ((2^k-Suc n)+Suc n)) initial =
      (p,pos,Some outcome)"
    by (simp only: funpow_add comp_apply reached comma_source_writer_stopped_funpow)
  have powered: "(comma_writer_advance comma_source_round_writer ^^ (2^k)) initial = (p,pos,Some outcome)"
    by (subst size) (rule joined)
  show ?thesis by (simp only: comma_symbolic_writer_dyadic_advance powered)
qed

theorem comma_source_dyadic_fork_writer_exact:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and stop: "comma_guarded_source_action k (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
  obtains terminal where
    "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,terminal,Some (Comma_Round_Fork a 0))"
    "comma_large_children (comma_sector_number terminal) (p+n) (comma_chart_value (p+n) terminal) =
      [comma_boundary_value (Comma_N,a,(p+n) mod 924) (p+n),
       comma_boundary_value (Comma_Z,a,(p+n) mod 924) (p+n)]"
    "\<And>j. j \<le> comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None) \<Longrightarrow>
      comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None)-j)
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (p+n) terminal)"
proof -
  have phase: "p mod 924 < 924" by simp
  have first: "n < 2^k \<and> (\<exists>c. comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some c \<and>
      comma_guarded_source_action 0 c (((p mod 924)+n) mod 924) = Comma_Guarded_Stop 0 (Comma_Terminal_Fork a))"
    using comma_guarded_source_prefix_exact[OF phase, of k "comma_offset_orbit x"]
    by (simp only: stop comma_guarded_decade.case)
  then obtain c where span: "n < 2^k" and prefix:
    "comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some c"
    and atom: "comma_guarded_source_action 0 c (((p mod 924)+n) mod 924) =
      Comma_Guarded_Stop 0 (Comma_Terminal_Fork a)" by blast
  obtain y where y: "y \<le> 90" and orbit: "comma_offset_orbit y = c"
    and state: "(comma_writer_advance comma_source_round_writer ^^ n) (p,Comma_Entry 1 0 x,None) =
      (p+n,Comma_Entry 1 0 y,None)"
    using comma_guarded_source_prefix_writer_state[OF offset exponent prefix] by blast
  have atom': "comma_guarded_source_action 0 (comma_offset_orbit y) ((p+n) mod 924) =
      Comma_Guarded_Stop 0 (Comma_Terminal_Fork a)"
    using atom orbit by (simp only: mod_add_left_eq)
  have exponent': "5 \<le> p+n" using exponent by simp
  obtain elapsed terminal where receipt:
    "comma_symbolic_round_receipt (p+n) (Comma_Entry 1 0 y) =
      (elapsed,terminal,Comma_Round_Fork a 0)"
    and order: "comma_large_children (comma_sector_number terminal) (p+n) (comma_chart_value (p+n) terminal) =
      [comma_boundary_value (Comma_N,a,(p+n) mod 924) (p+n),
       comma_boundary_value (Comma_Z,a,(p+n) mod 924) (p+n)]"
    using comma_source_atom_fork_order[OF y exponent' atom'] by blast
  have terminal_step: "comma_writer_advance comma_source_round_writer (p+n,Comma_Entry 1 0 y,None) =
      (p+n,terminal,Some (Comma_Round_Fork a 0))"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case receipt comma_round_result.case)
  have advance: "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,terminal,Some (Comma_Round_Fork a 0))"
    by (rule comma_source_dyadic_writer_after_stop[OF state terminal_step span])
  have admitted: "comma_source_writer_admitted (p,Comma_Entry 1 0 x,None)"
    using offset exponent by (simp add: comma_source_writer_admitted_def)
  have cuts: "comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None)-j)
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (p+n) terminal)"
    if bound: "j \<le> comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None)" for j
  proof -
    note sound = comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound, of k]
    note physical = comma_symbolic_writer_checked_cut[OF sound admitted bound]
    show ?thesis using physical by (simp only: comma_source_writer_value_def prod.case advance)
  qed
  show thesis by (rule that[OF advance order cuts])
qed

theorem comma_source_dyadic_landmine_writer_exact:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and stop: "comma_guarded_source_action k (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop n (Comma_Terminal_Landmine)"
  obtains terminal where
    "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,terminal,Some (Comma_Round_Landmine 0))"
    "\<nexists>target. comma_child (comma_chart_value (p+n) terminal) target"
    "\<And>j. j \<le> comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None) \<Longrightarrow>
      comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None)-j)
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (p+n) terminal)"
proof -
  have phase: "p mod 924 < 924" by simp
  have first: "n < 2^k \<and> (\<exists>c. comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some c \<and>
      comma_guarded_source_action 0 c (((p mod 924)+n) mod 924) = Comma_Guarded_Stop 0 (Comma_Terminal_Landmine))"
    using comma_guarded_source_prefix_exact[OF phase, of k "comma_offset_orbit x"]
    by (simp only: stop comma_guarded_decade.case)
  then obtain c where span: "n < 2^k" and prefix:
    "comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some c"
    and atom: "comma_guarded_source_action 0 c (((p mod 924)+n) mod 924) =
      Comma_Guarded_Stop 0 (Comma_Terminal_Landmine)" by blast
  obtain y where y: "y \<le> 90" and orbit: "comma_offset_orbit y = c"
    and state: "(comma_writer_advance comma_source_round_writer ^^ n) (p,Comma_Entry 1 0 x,None) =
      (p+n,Comma_Entry 1 0 y,None)"
    using comma_guarded_source_prefix_writer_state[OF offset exponent prefix] by blast
  have atom': "comma_guarded_source_action 0 (comma_offset_orbit y) ((p+n) mod 924) =
      Comma_Guarded_Stop 0 (Comma_Terminal_Landmine)"
    using atom orbit by (simp only: mod_add_left_eq)
  have exponent': "5 \<le> p+n" using exponent by simp
  obtain elapsed terminal where receipt:
    "comma_symbolic_round_receipt (p+n) (Comma_Entry 1 0 y) =
      (elapsed,terminal,Comma_Round_Landmine 0)"
    and no_child: "\<nexists>target. comma_child (comma_chart_value (p+n) terminal) target"
    using comma_source_atom_landmine_physical[OF y exponent' atom'] by blast
  have terminal_step: "comma_writer_advance comma_source_round_writer (p+n,Comma_Entry 1 0 y,None) =
      (p+n,terminal,Some (Comma_Round_Landmine 0))"
    by (simp only: comma_source_round_writer_def comma_symbolic_writer_action.select_convs
      prod.case option.case receipt comma_round_result.case)
  have advance: "comma_writer_advance (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None) = (p+n,terminal,Some (Comma_Round_Landmine 0))"
    by (rule comma_source_dyadic_writer_after_stop[OF state terminal_step span])
  have admitted: "comma_source_writer_admitted (p,Comma_Entry 1 0 x,None)"
    using offset exponent by (simp add: comma_source_writer_admitted_def)
  have cuts: "comma_literal_path j (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j) \<and>
      comma_literal_path (comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
          (p,Comma_Entry 1 0 x,None)-j)
        (comma_writer_point (comma_symbolic_writer_dyadic k comma_source_round_writer) (p,Comma_Entry 1 0 x,None) j)
        (comma_chart_value (p+n) terminal)"
    if bound: "j \<le> comma_writer_duration (comma_symbolic_writer_dyadic k comma_source_round_writer)
      (p,Comma_Entry 1 0 x,None)" for j
  proof -
    note sound = comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound, of k]
    note physical = comma_symbolic_writer_checked_cut[OF sound admitted bound]
    show ?thesis using physical by (simp only: comma_source_writer_value_def prod.case advance)
  qed
  show thesis by (rule that[OF advance no_child cuts])
qed

ML \<open>
  val checked = @{thms comma_guarded_source_prefix_writer_state comma_source_writer_stopped_funpow
    comma_source_dyadic_writer_after_stop comma_source_dyadic_fork_writer_exact
    comma_source_dyadic_landmine_writer_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Typed prefix writer state"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in prefix writer state";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped prefix writer state proof" else ();
\<close>

end
