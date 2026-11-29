theory Comma_Symbolic_Boundary_Round_Guards
  imports Comma_Source_Action_Writer_Bridge.Comma_Source_Action_Writer_Bridge
begin

unbundle bit_operations_syntax

text \<open>The boundary chart selects one port program for all exponent
residues. Its full-support guarded row gives the control of the physical
receipt, including the actual crossing offset and any direct terminal.\<close>

lemma comma_boundary_source_program:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
  obtains program where
    "comma_semantic_port_program_of_source (comma_finite_initial q) = Some program"
    "comma_canonical_position_admitted (comma_finite_initial q)"
    "comma_finite_initial q = comma_source_continuation_base (comma_finite_initial q)"
proof -
  obtain kind a r where q: "q = (kind,a,r)" by (cases q) auto
  have a: "2 \<le> a" "a \<le> 9" using valid by (simp_all add: q comma_boundary_valid_def)
  show thesis
  proof (cases kind)
    case Comma_N
    have source: "comma_finite_initial q = Comma_Near (a-1) 0 1"
      using Comma_N by (simp add: q comma_finite_initial_def)
    have digit: "1 \<le> a-1" "a-1 \<le> 9" using a by arith+
    have headroom: "1 \<le> (1::nat)" "(1::nat) \<le> 540" by simp_all
    have "comma_semantic_port_program_of_source (comma_finite_initial q) =
      Some (comma_near_control_program (a-1) 1)"
      by (simp only: source comma_semantic_port_program_of_near[OF digit headroom])
    moreover have "comma_canonical_position_admitted (comma_finite_initial q)"
      using digit by (simp add: source comma_canonical_position_admitted_def)
    moreover have "comma_finite_initial q = comma_source_continuation_base (comma_finite_initial q)"
      by (simp add: source)
    ultimately show thesis by (rule that)
  next
    case Comma_Z
    have source: "comma_finite_initial q = Comma_Entry a 0 0"
      using Comma_Z by (simp add: q comma_finite_initial_def)
    have entry: "comma_sector_entry_bound a 0"
      using a by (auto simp: comma_sector_entry_bound_def)
    have digit: "1 \<le> a" "a \<le> 9" using a by simp_all
    obtain program where program: "comma_entry_control_program a 0 = Some program"
      using comma_entry_control_program_core[OF digit, where x=0] by blast
    have "comma_semantic_port_program_of_source (comma_finite_initial q) = Some program"
      by (simp only: source comma_semantic_port_program_of_entry[OF entry] program)
    moreover have "comma_canonical_position_admitted (comma_finite_initial q)"
      using entry by (simp add: source comma_canonical_position_admitted_def)
    moreover have "comma_finite_initial q = comma_source_continuation_base (comma_finite_initial q)"
      by (simp add: source)
    ultimately show thesis by (rule that)
  qed
qed

theorem comma_boundary_guarded_round_exact:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and binding: "comma_semantic_port_program_of_source (comma_finite_initial q) = Some program"
    and phase: "snd (snd q) = p mod 924"
  shows "(\<exists>support. (support,outcome) \<in> set (comma_guarded_round_rows program 0 (mask 924))
      \<and> bit support (snd (snd q))) =
    (outcome = snd (snd (comma_symbolic_round_receipt p (comma_finite_initial q))))"
proof -
  let ?source = "comma_finite_initial q"
  let ?r = "snd (snd q)"
  have bound: "?r < 924" by (simp only: phase; simp)
  obtain guarded where canonical: "comma_canonical_position_admitted ?source"
    and base: "?source = comma_source_continuation_base ?source"
    using comma_boundary_source_program[OF valid] by blast
  have admitted: "comma_round_admitted ?source"
    by (rule comma_canonical_position_implies_round_admitted[OF canonical])
  have unshifted: "comma_shift_position 0 ?source = ?source"
    by (cases ?source) simp_all
  have source: "comma_semantic_phase_program_round ?r program 0 =
      comma_decisive_endpoint_round ?r ?source"
    using comma_semantic_phase_program_round_exact[OF canonical admitted base binding, of ?r 0]
    by (simp only: unshifted)
  have receipt: "snd (snd (comma_symbolic_round_receipt p ?source)) =
      comma_decisive_endpoint_round ?r ?source"
    using comma_symbolic_round_receipt_control[of p ?source] by (simp only: phase)
  have full: "bit (mask 924 :: nat) ?r" using bound by (simp add: bit_mask_iff)
  show ?thesis
    using comma_guarded_round_rows_point[OF bound, of outcome program 0 "mask 924"]
    by (simp add: source receipt full)
qed

text \<open>At a direct stop retain the boundary round's physical exponent
offset. At a crossing the dyadic provider starts in the next decade, so a
subsequent stop contributes one more decade to the child phase.\<close>

fun comma_guarded_boundary_stop ::
    "nat \<Rightarrow> nat \<Rightarrow> comma_round_result \<Rightarrow> comma_guarded_decade" where
  "comma_guarded_boundary_stop k r (Comma_Round_Fork a delta) =
    Comma_Guarded_Stop delta (Comma_Terminal_Fork a)"
| "comma_guarded_boundary_stop k r (Comma_Round_Landmine delta) =
    Comma_Guarded_Stop delta Comma_Terminal_Landmine"
| "comma_guarded_boundary_stop k r (Comma_Round_Cross (Comma_Entry f delta x)) =
    (if f = 1 \<and> delta = 1 \<and> x \<le> 90 then
      (case comma_guarded_source_action k (comma_offset_orbit x) ((r+1) mod 924) of
        Comma_Guarded_Stop n terminal \<Rightarrow> Comma_Guarded_Stop (Suc n) terminal
      | Comma_Guarded_Live cid \<Rightarrow> Comma_Guarded_Live cid
      | Comma_Guarded_Invalid \<Rightarrow> Comma_Guarded_Invalid)
     else Comma_Guarded_Invalid)"
| "comma_guarded_boundary_stop k r (Comma_Round_Cross (Comma_Near f delta h)) = Comma_Guarded_Invalid"
| "comma_guarded_boundary_stop k r Comma_Round_Invalid = Comma_Guarded_Invalid"

lemma comma_boundary_guarded_crossing:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q"
    and binding: "comma_semantic_port_program_of_source (comma_finite_initial q) = Some program"
    and phase: "snd (snd q) = p mod 924"
    and member: "(support,Comma_Round_Cross position) \<in> set (comma_guarded_round_rows program 0 (mask 924))"
    and active: "bit support (snd (snd q))"
  obtains x where "x \<le> 90" "position = Comma_Entry 1 1 x"
proof -
  have selected: "\<exists>guard. (guard,Comma_Round_Cross position) \<in> set (comma_guarded_round_rows program 0 (mask 924))
    \<and> bit guard (snd (snd q))"
    by (rule exI[of _ support], intro conjI member active)
  have control: "Comma_Round_Cross position =
      snd (snd (comma_symbolic_round_receipt p (comma_finite_initial q)))"
    by (rule iffD1[OF comma_boundary_guarded_round_exact[OF valid binding phase] selected])
  have source: "comma_round_admitted (comma_finite_initial q)"
    and delta: "comma_round_delta (comma_finite_initial q) = 0"
    using valid by (cases q; auto simp: comma_finite_initial_def comma_boundary_valid_def)+
  have crossing: "comma_decisive_endpoint_round (p mod 924) (comma_finite_initial q) =
      Comma_Round_Cross position"
    using control by (simp only: comma_symbolic_round_receipt_control)
  have shape: "\<exists>x\<le>90. position = Comma_Entry 1 1 x"
    using comma_decisive_cross_shape[OF source crossing] by (simp only: delta One_nat_def)
  obtain x where "x \<le> 90" "position = Comma_Entry 1 1 x"
    using shape by blast
  then show thesis by (rule that)
qed

fun comma_guarded_boundary_atom :: "comma_round_result \<Rightarrow> comma_guarded_decade" where
  "comma_guarded_boundary_atom (Comma_Round_Fork a d) = Comma_Guarded_Stop d (Comma_Terminal_Fork a)"
| "comma_guarded_boundary_atom (Comma_Round_Landmine d) = Comma_Guarded_Stop d Comma_Terminal_Landmine"
| "comma_guarded_boundary_atom (Comma_Round_Cross (Comma_Entry f d x)) =
    (if f = 1 \<and> d = 1 \<and> x \<le> 90 then Comma_Guarded_Live (comma_offset_orbit x)
      else Comma_Guarded_Invalid)"
| "comma_guarded_boundary_atom (Comma_Round_Cross (Comma_Near f d h)) = Comma_Guarded_Invalid"
| "comma_guarded_boundary_atom Comma_Round_Invalid = Comma_Guarded_Invalid"

lemma comma_guarded_boundary_stop_join:
  "comma_guarded_ordered_action 1 (comma_guarded_boundary_atom \<circ> round_at)
    (comma_guarded_source_action k) phase = comma_guarded_boundary_stop k phase (round_at phase)"
proof (cases "round_at phase")
  case (Comma_Round_Cross position)
  show ?thesis
  proof (cases position)
    case (Comma_Entry f d x)
    show ?thesis using Comma_Round_Cross Comma_Entry
      by (cases "comma_guarded_source_action k (comma_offset_orbit x) ((phase+1) mod 924)")
        (simp_all add: comma_guarded_ordered_action_def)
  next
    case Comma_Near
    then show ?thesis using Comma_Round_Cross by (simp add: comma_guarded_ordered_action_def)
  qed
qed (simp_all add: comma_guarded_ordered_action_def)

theorem comma_boundary_guarded_stop_rows_exact:
  assumes round: "\<And>phase outcome. phase < 924 \<Longrightarrow>
    (\<exists>support. (support,outcome) \<in> set first_round \<and> bit support phase) = (outcome = source_round phase)"
    and dyadic: "\<And>cid. comma_guarded_rows_exact (receivers cid) (comma_guarded_source_action k cid)"
  shows "comma_guarded_rows_exact
    (comma_guarded_decade_join 1
      (map (\<lambda>(support,result). (support,comma_guarded_boundary_atom result)) first_round) receivers)
    (\<lambda>phase. comma_guarded_boundary_stop k phase (source_round phase))"
proof -
  have first: "comma_guarded_rows_exact
      (map (\<lambda>(support,result). (support,comma_guarded_boundary_atom result)) first_round)
      (comma_guarded_boundary_atom \<circ> source_round)"
  proof (unfold comma_guarded_rows_exact_def, intro allI impI)
    fix phase :: nat and out :: comma_guarded_decade
    assume phase: "phase < 924"
    have "(\<exists>g. (g,out) \<in> set (map (\<lambda>(support,result). (support,comma_guarded_boundary_atom result)) first_round)
          \<and> bit g phase) =
        (\<exists>result. (\<exists>g. (g,result) \<in> set first_round \<and> bit g phase)
          \<and> out = comma_guarded_boundary_atom result)"
      by (auto simp: image_iff split: prod.splits)
    then show "(\<exists>g. (g,out) \<in> set (map (\<lambda>(support,result). (support,comma_guarded_boundary_atom result)) first_round)
          \<and> bit g phase) = (out = (comma_guarded_boundary_atom \<circ> source_round) phase)"
      by (simp only: round[OF phase] comp_apply; blast)
  qed
  have joined: "comma_guarded_rows_exact
    (comma_guarded_decade_join 1
      (map (\<lambda>(support,result). (support,comma_guarded_boundary_atom result)) first_round) receivers)
    (comma_guarded_ordered_action 1 (comma_guarded_boundary_atom \<circ> source_round) (comma_guarded_source_action k))"
  proof (rule comma_guarded_join_exact[OF first])
    fix cid
    show "comma_guarded_rows_exact (receivers cid) (comma_guarded_source_action k cid)" by (rule dyadic)
  qed
  show ?thesis using joined
    by (simp only: comma_guarded_rows_exact_def comma_guarded_boundary_stop_join)
qed

lemma comma_boundary_north_program:
  assumes "2 \<le> a" "a \<le> 9"
  shows "comma_semantic_port_program_of_source (comma_finite_initial (Comma_N,a,r)) =
    Some (Comma_Near_Boundary_Program (a-1))"
proof -
  have digit: "1 \<le> a-1" "a-1 \<le> 9" "a-1 < 9" using assms by arith+
  have headroom: "1 \<le> (1::nat)" "(1::nat) \<le> 540" by simp_all
  have source: "comma_finite_initial (Comma_N,a,r) = Comma_Near (a-1) 0 1"
    by (simp add: comma_finite_initial_def)
  have inlet: "comma_semantic_port_program_of_source (Comma_Near (a-1) 0 1) =
      Some (comma_near_control_program (a-1) 1)"
    by (rule comma_semantic_port_program_of_near[OF digit(1,2) headroom])
  have program: "comma_near_control_program (a-1) 1 = Comma_Near_Boundary_Program (a-1)"
    using digit(3) by (simp add: comma_near_control_program_def)
  show ?thesis
    by (simp only: source inlet program)
qed

lemma comma_boundary_zero_program:
  assumes "2 \<le> a" "a \<le> 9"
  shows "comma_semantic_port_program_of_source (comma_finite_initial (Comma_Z,a,r)) =
    comma_entry_control_program a 0"
proof -
  have bound: "comma_sector_entry_bound a 0"
    using assms by (auto simp: comma_sector_entry_bound_def)
  show ?thesis by (simp add: comma_finite_initial_def comma_semantic_port_program_of_entry[OF bound])
qed

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy;
    val natT = @{typ nat};
    val phase = Var (("phase", 0), natT);
    val constructor_context = Comma_Entry_Arithmetic.natural_context ctxt
      |> Simplifier.add_simps @{thms comma_boundary_north_program comma_boundary_zero_program
        comma_entry_control_program_def comma_finite_period_fast_def
        comma_core_lift_parameters comma_phase_core_of_modulus_def
        nth_Cons' nth_Cons_0 gcd_nat.simps option.map};
    fun build kind digit =
      let
        val q = HOLogic.mk_prod (kind, HOLogic.mk_prod (HOLogic.mk_number natT digit, phase));
        val request = @{term comma_semantic_port_program_of_source} $ (@{term comma_finite_initial} $ q);
        val theorem = Simplifier.rewrite constructor_context (Thm.cterm_of ctxt request);
        val rhs = Thm.term_of (Thm.rhs_of theorem);
        val program = (case rhs of
          Const (name, _) $ result =>
            if name = @{const_name Some} then result else error "Boundary source has no program"
        | _ => error ("Unreduced boundary program for digit " ^ Int.toString digit ^
            ": " ^ Syntax.string_of_term ctxt rhs));
        val _ = if Thm.term_of (Thm.lhs_of theorem) aconv request andalso
            not (Term.is_open program) andalso null (Term.add_vars program []) andalso
            null (Term.add_frees program []) andalso null (Thm.hyps_of theorem) andalso
            Thm.nprems_of theorem = 0 andalso null (Thm.tpairs_of theorem)
          then () else error "Boundary program theorem changed its constructor request";
      in theorem RS @{thm meta_eq_to_obj_eq} end;
    val programs = maps (fn kind => map (build kind) (2 upto 9)) [@{term Comma_N}, @{term Comma_Z}];
    val (_, next) = Local_Theory.note ((Binding.name "comma_boundary_source_programs", []), programs) lthy;
  in next end
\<close>

ML \<open>
  val checked = @{thms comma_boundary_source_program comma_boundary_guarded_round_exact
    comma_guarded_boundary_stop.simps comma_boundary_guarded_crossing comma_boundary_source_programs
    comma_boundary_guarded_stop_rows_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary guarded round"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in boundary guarded round";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped boundary guarded round proof" else ();
\<close>

end
