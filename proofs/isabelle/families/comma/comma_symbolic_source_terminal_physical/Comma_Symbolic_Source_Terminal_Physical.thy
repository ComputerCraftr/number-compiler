theory Comma_Symbolic_Source_Terminal_Physical
  imports Comma_Symbolic_Source_Prefix_Physical.Comma_Symbolic_Source_Prefix_Physical
    Comma_Symbolic_Source_Terminal_Class.Comma_Symbolic_Source_Terminal_Class
begin

text \<open>A typed dyadic first stop supplies its exact closed Live prefix;
the physical refinement retains the actual receiving offset and exponent.
Both results remain conditional on the source-issued dyadic stop.\<close>

theorem comma_source_dyadic_fork_physical:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and stop: "comma_guarded_source_action k (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
  obtains y first_weight terminal_weight terminal where
    "n < 2^k" "y \<le> 90"
    "comma_literal_path first_weight (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (p+n) (Comma_Entry 1 0 y))"
    "comma_symbolic_round_receipt (p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Fork a 0)"
    "comma_literal_path terminal_weight (comma_chart_value (p+n) (Comma_Entry 1 0 y))
      (comma_chart_value (p+n) terminal)"
    "comma_large_children (comma_sector_number terminal) (p+n) (comma_chart_value (p+n) terminal) =
      [comma_boundary_value (Comma_N,a,(p+n) mod 924) (p+n),
       comma_boundary_value (Comma_Z,a,(p+n) mod 924) (p+n)]"
    "\<And>j. j \<le> terminal_weight \<Longrightarrow>
      comma_literal_path j (comma_chart_value (p+n) (Comma_Entry 1 0 y))
        (comma_symbolic_round_point (p+n) (Comma_Entry 1 0 y) j) \<and>
      comma_literal_path (terminal_weight-j)
        (comma_symbolic_round_point (p+n) (Comma_Entry 1 0 y) j) (comma_chart_value (p+n) terminal)"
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
  obtain y first_weight where y: "y \<le> 90" and orbit: "comma_offset_orbit y = c"
    and path: "comma_literal_path first_weight (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (p+n) (Comma_Entry 1 0 y))"
    using comma_guarded_source_prefix_physical[OF offset exponent prefix] by blast
  have atom': "comma_guarded_source_action 0 (comma_offset_orbit y) ((p+n) mod 924) =
      Comma_Guarded_Stop 0 (Comma_Terminal_Fork a)"
    using atom orbit by (simp only: mod_add_left_eq)
  have exponent': "5 \<le> p+n" using exponent by simp
  obtain terminal_weight terminal where receipt:
    "comma_symbolic_round_receipt (p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Fork a 0)"
    and physical: "comma_literal_path terminal_weight (comma_chart_value (p+n) (Comma_Entry 1 0 y))
      (comma_chart_value (p+n) terminal)"
    and order: "comma_large_children (comma_sector_number terminal) (p+n) (comma_chart_value (p+n) terminal) =
      [comma_boundary_value (Comma_N,a,(p+n) mod 924) (p+n),
       comma_boundary_value (Comma_Z,a,(p+n) mod 924) (p+n)]"
    using comma_source_atom_fork_order[OF y exponent' atom'] by blast
  have admitted: "comma_round_admitted (Comma_Entry 1 0 y)" using y by simp
  have cuts: "comma_literal_path j (comma_chart_value (p+n) (Comma_Entry 1 0 y))
        (comma_symbolic_round_point (p+n) (Comma_Entry 1 0 y) j) \<and>
      comma_literal_path (terminal_weight-j)
        (comma_symbolic_round_point (p+n) (Comma_Entry 1 0 y) j) (comma_chart_value (p+n) terminal)"
    if j: "j \<le> terminal_weight" for j
    using comma_symbolic_round_cut_exact[OF admitted exponent', of j] j receipt by simp
  show thesis by (rule that[OF span y path receipt physical order cuts])
qed

theorem comma_source_dyadic_landmine_physical:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and stop: "comma_guarded_source_action k (comma_offset_orbit x) (p mod 924) =
      Comma_Guarded_Stop n Comma_Terminal_Landmine"
  obtains y first_weight terminal_weight terminal where
    "n < 2^k" "y \<le> 90"
    "comma_literal_path first_weight (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (p+n) (Comma_Entry 1 0 y))"
    "comma_symbolic_round_receipt (p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Landmine 0)"
    "comma_literal_path terminal_weight (comma_chart_value (p+n) (Comma_Entry 1 0 y))
      (comma_chart_value (p+n) terminal)"
    "\<nexists>target. comma_child (comma_chart_value (p+n) terminal) target"
proof -
  have phase: "p mod 924 < 924" by simp
  have first: "n < 2^k \<and> (\<exists>c. comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some c \<and>
      comma_guarded_source_action 0 c (((p mod 924)+n) mod 924) = Comma_Guarded_Stop 0 Comma_Terminal_Landmine)"
    using comma_guarded_source_prefix_exact[OF phase, of k "comma_offset_orbit x"]
    by (simp only: stop comma_guarded_decade.case)
  then obtain c where span: "n < 2^k" and prefix:
    "comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some c"
    and atom: "comma_guarded_source_action 0 c (((p mod 924)+n) mod 924) =
      Comma_Guarded_Stop 0 Comma_Terminal_Landmine" by blast
  obtain y first_weight where y: "y \<le> 90" and orbit: "comma_offset_orbit y = c"
    and path: "comma_literal_path first_weight (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (p+n) (Comma_Entry 1 0 y))"
    using comma_guarded_source_prefix_physical[OF offset exponent prefix] by blast
  have atom': "comma_guarded_source_action 0 (comma_offset_orbit y) ((p+n) mod 924) =
      Comma_Guarded_Stop 0 Comma_Terminal_Landmine"
    using atom orbit by (simp only: mod_add_left_eq)
  have exponent': "5 \<le> p+n" using exponent by simp
  obtain terminal_weight terminal where receipt:
    "comma_symbolic_round_receipt (p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Landmine 0)"
    and physical: "comma_literal_path terminal_weight (comma_chart_value (p+n) (Comma_Entry 1 0 y))
      (comma_chart_value (p+n) terminal)"
    and no_child: "\<nexists>target. comma_child (comma_chart_value (p+n) terminal) target"
    using comma_source_atom_landmine_physical[OF y exponent' atom'] by blast
  show thesis by (rule that[OF span y path receipt physical no_child])
qed

ML \<open>
  val checked = @{thms comma_source_dyadic_fork_physical comma_source_dyadic_landmine_physical};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Typed dyadic physical terminal"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in dyadic physical terminal";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped dyadic physical terminal proof" else ();
\<close>

end
