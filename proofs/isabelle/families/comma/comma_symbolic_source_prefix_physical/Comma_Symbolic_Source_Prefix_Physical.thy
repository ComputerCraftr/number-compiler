theory Comma_Symbolic_Source_Prefix_Physical
  imports Comma_Symbolic_Source_Fork_Class.Comma_Symbolic_Source_Fork_Class
begin

text \<open>Refine a checked sequence of typed Live decade actions to one
physical path, preserving the actual offset and exponent at its endpoint.
The induction checks the already defined source prefix; it constructs no
occurrence list and adds no occurrence index to a source key.\<close>

lemma comma_symbolic_cross_receipt_terminal:
  assumes source: "comma_round_admitted source" and exponent: "5 \<le> p"
    and receipt: "comma_symbolic_round_receipt p source = (elapsed,terminal,Comma_Round_Cross successor_pos)"
  shows "terminal = successor_pos"
  using source exponent receipt
proof (induction p source arbitrary: elapsed terminal successor_pos
    rule: comma_symbolic_round_receipt.induct[case_names step])
  case (step p source)
  obtain target event where packet:
    "comma_decisive_endpoint_packet (p mod 924) source = (target,event)"
    by (cases "comma_decisive_endpoint_packet (p mod 924) source") auto
  show ?case
  proof (cases event)
    case (Comma_Next successor)
    show ?thesis
    proof (cases "comma_round_crossing target successor")
      case True
      have direct: "comma_symbolic_round_receipt p source =
          (Suc (comma_symbolic_sector_duration p source),successor,Comma_Round_Cross successor)"
        using step.prems packet Comma_Next True
        by (subst comma_symbolic_round_receipt.simps) (simp add: Let_def)
      show ?thesis using direct step.prems(3) by simp
    next
      case False
      have next_packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,Comma_Next successor)"
        using packet Comma_Next by simp
      have successor: "comma_round_admitted successor"
        using comma_symbolic_decisive_next_physical[OF step.prems(1,2) next_packet] by blast
      obtain n last outcome where tail_result:
        "comma_symbolic_round_receipt p successor = (n,last,outcome)"
        by (cases "comma_symbolic_round_receipt p successor") (auto split: prod.splits)
      have result: "comma_symbolic_round_receipt p source =
          (Suc (comma_symbolic_sector_duration p source)+n,last,outcome)"
        using step.prems packet Comma_Next False tail_result
        by (subst comma_symbolic_round_receipt.simps) (simp add: Let_def)
      have tail_cross: "comma_symbolic_round_receipt p successor = (n,terminal,Comma_Round_Cross successor_pos)"
        using step.prems(3) result tail_result by simp
      show ?thesis
        using step.IH step.prems packet Comma_Next False successor tail_cross
        by (auto simp: Let_def)
    qed
  next
    case (Comma_Fork a delta)
    then show ?thesis using step.prems packet
      by (subst (asm) comma_symbolic_round_receipt.simps) (auto simp: Let_def)
  next
    case (Comma_Landmine delta)
    then show ?thesis using step.prems packet
      by (subst (asm) comma_symbolic_round_receipt.simps) (auto simp: Let_def)
  next
    case Comma_Invalid
    then show ?thesis using step.prems packet
      by (subst (asm) comma_symbolic_round_receipt.simps) (auto simp: Let_def)
  qed
qed

lemma comma_guard_round_live_is_cross:
  assumes "comma_guard_round_result outcome = Comma_Guarded_Live cid"
  shows "\<exists>terminal. outcome = Comma_Round_Cross terminal"
  using assms
  by (cases outcome) (auto simp: comma_guard_round_result_def split: if_splits)

theorem comma_source_atom_live_physical:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and live: "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924) = Comma_Guarded_Live cid"
  obtains elapsed y where
    "y \<le> 90" "comma_offset_orbit y = cid"
    "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) =
      (elapsed,Comma_Entry 1 1 y,Comma_Round_Cross (Comma_Entry 1 1 y))"
    "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (Suc p) (Comma_Entry 1 0 y))"
proof -
  obtain elapsed terminal outcome where receipt:
    "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) = (elapsed,terminal,outcome)"
    by (cases "comma_symbolic_round_receipt p (Comma_Entry 1 0 x)") auto
  have guarded: "comma_guard_round_result outcome = Comma_Guarded_Live cid"
    using comma_source_writer_decade_atom[OF offset, of p] live receipt by simp
  obtain successor_pos where outcome: "outcome = Comma_Round_Cross successor_pos"
    using comma_guard_round_live_is_cross[OF guarded] by blast
  have admitted: "comma_round_admitted (Comma_Entry 1 0 x)" using offset by simp
  have control: "comma_decisive_endpoint_round (p mod 924) (Comma_Entry 1 0 x) = Comma_Round_Cross successor_pos"
    using comma_symbolic_round_receipt_control[of p "Comma_Entry 1 0 x"] receipt outcome by simp
  obtain y where y: "y \<le> 90" and successor_pos: "successor_pos = Comma_Entry 1 1 y"
    using comma_decisive_cross_shape[OF admitted control] by auto
  have exact: "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) =
      (elapsed,terminal,Comma_Round_Cross (Comma_Entry 1 1 y))"
    using receipt by (simp only: outcome successor_pos)
  have terminal_eq: "terminal = Comma_Entry 1 1 y"
    by (rule comma_symbolic_cross_receipt_terminal[OF admitted exponent exact])
  have orbit: "comma_offset_orbit y = cid"
    using guarded outcome successor_pos y
    by (simp add: comma_guard_round_result_def comma_decade_root_admitted_def)
  have physical: "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (Suc p) (Comma_Entry 1 0 y))"
    using comma_symbolic_round_receipt_physical[OF exponent admitted] exact terminal_eq
    by (simp add: comma_chart_value_def)
  have final_receipt: "comma_symbolic_round_receipt p (Comma_Entry 1 0 x) =
      (elapsed,Comma_Entry 1 1 y,Comma_Round_Cross (Comma_Entry 1 1 y))"
    using exact by (simp only: terminal_eq)
  show thesis by (rule that[OF y orbit final_receipt physical])
qed

theorem comma_guarded_source_prefix_physical:
  assumes offset: "x \<le> 90" and exponent: "5 \<le> p"
    and prefix: "comma_guarded_source_prefix n (comma_offset_orbit x) (p mod 924) = Some target"
  obtains y elapsed where
    "y \<le> 90" "comma_offset_orbit y = target"
    "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
      (comma_chart_value (p+n) (Comma_Entry 1 0 y))"
proof -
  have physical: "\<exists>y elapsed. y \<le> 90 \<and> comma_offset_orbit y = target \<and>
      comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_chart_value (p+n) (Comma_Entry 1 0 y))"
    using offset exponent prefix
  proof (induction n arbitrary: p x target)
    case 0
    then show ?case by (intro exI[of _ x] exI[of _ 0]) (simp add: comma_literal_path.zero)
  next
    case (Suc n)
    obtain cid where action:
      "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924) = Comma_Guarded_Live cid"
      and later: "comma_guarded_source_prefix n cid (((p mod 924)+1) mod 924) = Some target"
      using Suc.prems(3)
      by (cases "comma_guarded_source_action 0 (comma_offset_orbit x) (p mod 924)")
        (auto simp only: comma_guarded_source_prefix.simps comma_guarded_decade.case option.distinct)
    obtain elapsed y where y: "y \<le> 90" and orbit: "comma_offset_orbit y = cid"
      and path: "comma_literal_path elapsed (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_chart_value (Suc p) (Comma_Entry 1 0 y))"
      using comma_source_atom_live_physical[OF Suc.prems(1,2) action] by blast
    have phase_eq: "((p mod 924)+1) mod 924 = (Suc p) mod 924"
      by (simp only: Suc_eq_plus1 mod_add_left_eq)
    have later': "comma_guarded_source_prefix n (comma_offset_orbit y) ((Suc p) mod 924) = Some target"
      using later by (simp only: orbit phase_eq)
    have exponent': "5 \<le> Suc p" using Suc.prems(2) by simp
    obtain z later_elapsed where z: "z \<le> 90" and zclass: "comma_offset_orbit z = target"
      and tail: "comma_literal_path later_elapsed (comma_chart_value (Suc p) (Comma_Entry 1 0 y))
        (comma_chart_value (Suc p+n) (Comma_Entry 1 0 z))"
      using Suc.IH[OF y exponent' later'] by blast
    have total: "comma_literal_path (elapsed+later_elapsed) (comma_chart_value p (Comma_Entry 1 0 x))
        (comma_chart_value (p+Suc n) (Comma_Entry 1 0 z))"
      using comma_literal_path_append[OF path tail] by simp
    show ?case using z zclass total by blast
  qed
  then show thesis by (auto intro: that)
qed

ML \<open>
  val checked = @{thms comma_symbolic_cross_receipt_terminal comma_guard_round_live_is_cross comma_source_atom_live_physical
    comma_guarded_source_prefix_physical};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Typed source physical prefixes"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in source physical prefixes";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped source physical prefix proof" else ();
\<close>

end
