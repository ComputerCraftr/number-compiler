theory Comma_Symbolic_Boundary_Terminal_Physical
  imports Comma_Symbolic_Source_Terminal_Physical.Comma_Symbolic_Source_Terminal_Physical
begin

text \<open>Connect an admitted physical boundary source to the exact Entry
receiver of its first crossing, then consume a source-issued dyadic stop.
The assumptions do not claim that every boundary crosses or that B32 closes.\<close>

text \<open>Sources whose first round stops directly retain that physical
receipt; they do not need to enter the dyadic continuation.\<close>

theorem comma_boundary_round_fork_physical:
  fixes q :: comma_boundary_state
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and receipt: "comma_symbolic_round_receipt p (comma_finite_initial q) =
      (elapsed,terminal,Comma_Round_Fork a delta)"
  shows "comma_literal_path elapsed (comma_boundary_value q p) (comma_chart_value p terminal)"
    and "comma_large_children (comma_sector_number terminal) (p+delta) (comma_chart_value p terminal) =
      [comma_boundary_value (Comma_N,a,(p+delta) mod 924) (p+delta),
       comma_boundary_value (Comma_Z,a,(p+delta) mod 924) (p+delta)]"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  show "comma_literal_path elapsed (comma_boundary_value q p) (comma_chart_value p terminal)"
    using comma_symbolic_round_receipt_physical[OF exponent admitted] receipt
      comma_chart_initial_refines_boundary[OF source, of p] by simp
  show "comma_large_children (comma_sector_number terminal) (p+delta) (comma_chart_value p terminal) =
      [comma_boundary_value (Comma_N,a,(p+delta) mod 924) (p+delta),
       comma_boundary_value (Comma_Z,a,(p+delta) mod 924) (p+delta)]"
    using comma_symbolic_round_fork_order[OF exponent admitted receipt]
    by (simp add: comma_boundary_value_def comma_near_boundary_def comma_zero_boundary_def)
qed

theorem comma_boundary_round_landmine_physical:
  fixes q :: comma_boundary_state
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and receipt: "comma_symbolic_round_receipt p (comma_finite_initial q) =
      (elapsed,terminal,Comma_Round_Landmine delta)"
  shows "comma_literal_path elapsed (comma_boundary_value q p) (comma_chart_value p terminal)"
    and "\<nexists>target. comma_child (comma_chart_value p terminal) target"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  note physical = comma_symbolic_round_landmine_physical[OF exponent admitted receipt]
  show "comma_literal_path elapsed (comma_boundary_value q p) (comma_chart_value p terminal)"
    using physical(1) comma_chart_initial_refines_boundary[OF source, of p] by simp
  show "\<nexists>target. comma_child (comma_chart_value p terminal) target" by (rule physical(2))
qed

theorem comma_boundary_dyadic_fork_physical:
  fixes q :: comma_boundary_state
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "snd (snd q) = p mod 924" and offset: "x \<le> 90"
    and crossing: "comma_symbolic_round_receipt p (comma_finite_initial q) =
      (initial_weight,Comma_Entry 1 1 x,Comma_Round_Cross (Comma_Entry 1 1 x))"
    and stop: "comma_guarded_source_action k (comma_offset_orbit x) ((snd (snd q)+1) mod 924) =
      Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
  obtains y prefix_weight terminal_weight terminal where
    "n < 2^k" "y \<le> 90"
    "comma_literal_path (initial_weight+prefix_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
    "comma_symbolic_round_receipt (Suc p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Fork a 0)"
    "comma_literal_path (initial_weight+prefix_weight+terminal_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) terminal)"
    "comma_large_children (comma_sector_number terminal) (Suc p+n) (comma_chart_value (Suc p+n) terminal) =
      [comma_boundary_value (Comma_N,a,(Suc p+n) mod 924) (Suc p+n),
       comma_boundary_value (Comma_Z,a,(Suc p+n) mod 924) (Suc p+n)]"
    "\<And>j. j \<le> terminal_weight \<Longrightarrow>
      comma_literal_path j (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))
        (comma_symbolic_round_point (Suc p+n) (Comma_Entry 1 0 y) j) \<and>
      comma_literal_path (terminal_weight-j)
        (comma_symbolic_round_point (Suc p+n) (Comma_Entry 1 0 y) j)
        (comma_chart_value (Suc p+n) terminal)"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  have first: "comma_literal_path initial_weight (comma_boundary_value q p)
      (comma_chart_value (Suc p) (Comma_Entry 1 0 x))"
    using comma_symbolic_round_receipt_physical[OF exponent admitted] crossing
      comma_chart_initial_refines_boundary[OF source, of p]
    by (simp add: comma_chart_value_def)
  have phase_eq: "(Suc p) mod 924 = (snd (snd q)+1) mod 924"
    by (simp only: phase mod_add_left_eq Suc_eq_plus1)
  have stop': "comma_guarded_source_action k (comma_offset_orbit x) ((Suc p) mod 924) =
      Comma_Guarded_Stop n (Comma_Terminal_Fork a)"
    using stop by (simp only: phase_eq)
  have exponent': "5 \<le> Suc p" using exponent by simp
  obtain y prefix_weight terminal_weight terminal where span: "n < 2^k" and y: "y \<le> 90"
    and prefix: "comma_literal_path prefix_weight (comma_chart_value (Suc p) (Comma_Entry 1 0 x))
      (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
    and receipt: "comma_symbolic_round_receipt (Suc p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Fork a 0)"
    and tail: "comma_literal_path terminal_weight (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))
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
    using comma_source_dyadic_fork_physical[OF offset exponent' stop'] by blast
  have joined: "comma_literal_path (initial_weight+prefix_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
    by (rule comma_literal_path_append[OF first prefix])
  have full: "comma_literal_path (initial_weight+prefix_weight+terminal_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) terminal)"
    by (rule comma_literal_path_append[OF joined tail])
  show thesis by (rule that[OF span y joined receipt full order cuts])
qed

theorem comma_boundary_dyadic_landmine_physical:
  fixes q :: comma_boundary_state
  assumes source: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "snd (snd q) = p mod 924" and offset: "x \<le> 90"
    and crossing: "comma_symbolic_round_receipt p (comma_finite_initial q) =
      (initial_weight,Comma_Entry 1 1 x,Comma_Round_Cross (Comma_Entry 1 1 x))"
    and stop: "comma_guarded_source_action k (comma_offset_orbit x) ((snd (snd q)+1) mod 924) =
      Comma_Guarded_Stop n Comma_Terminal_Landmine"
  obtains y prefix_weight terminal_weight terminal where
    "n < 2^k" "y \<le> 90"
    "comma_literal_path (initial_weight+prefix_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
    "comma_symbolic_round_receipt (Suc p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Landmine 0)"
    "comma_literal_path (initial_weight+prefix_weight+terminal_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) terminal)"
    "\<nexists>target. comma_child (comma_chart_value (Suc p+n) terminal) target"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    using source by (cases q; auto simp: comma_boundary_valid_def comma_finite_initial_def)
  have first: "comma_literal_path initial_weight (comma_boundary_value q p)
      (comma_chart_value (Suc p) (Comma_Entry 1 0 x))"
    using comma_symbolic_round_receipt_physical[OF exponent admitted] crossing
      comma_chart_initial_refines_boundary[OF source, of p]
    by (simp add: comma_chart_value_def)
  have phase_eq: "(Suc p) mod 924 = (snd (snd q)+1) mod 924"
    by (simp only: phase mod_add_left_eq Suc_eq_plus1)
  have stop': "comma_guarded_source_action k (comma_offset_orbit x) ((Suc p) mod 924) =
      Comma_Guarded_Stop n Comma_Terminal_Landmine"
    using stop by (simp only: phase_eq)
  have exponent': "5 \<le> Suc p" using exponent by simp
  obtain y prefix_weight terminal_weight terminal where span: "n < 2^k" and y: "y \<le> 90"
    and prefix: "comma_literal_path prefix_weight (comma_chart_value (Suc p) (Comma_Entry 1 0 x))
      (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
    and receipt: "comma_symbolic_round_receipt (Suc p+n) (Comma_Entry 1 0 y) =
      (terminal_weight,terminal,Comma_Round_Landmine 0)"
    and tail: "comma_literal_path terminal_weight (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))
      (comma_chart_value (Suc p+n) terminal)"
    and no_child: "\<nexists>target. comma_child (comma_chart_value (Suc p+n) terminal) target"
    using comma_source_dyadic_landmine_physical[OF offset exponent' stop'] by blast
  have joined: "comma_literal_path (initial_weight+prefix_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) (Comma_Entry 1 0 y))"
    by (rule comma_literal_path_append[OF first prefix])
  have full: "comma_literal_path (initial_weight+prefix_weight+terminal_weight) (comma_boundary_value q p)
      (comma_chart_value (Suc p+n) terminal)"
    by (rule comma_literal_path_append[OF joined tail])
  show thesis by (rule that[OF span y joined receipt full no_child])
qed

ML \<open>
  val checked = @{thms comma_boundary_round_fork_physical comma_boundary_round_landmine_physical
    comma_boundary_dyadic_fork_physical comma_boundary_dyadic_landmine_physical};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary dyadic physical fork"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in boundary dyadic fork";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped boundary dyadic fork proof" else ();
\<close>

end
