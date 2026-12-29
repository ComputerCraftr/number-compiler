theory Comma_Symbolic_Weighted_Sector
  imports Comma_Weighted_Round.Comma_Weighted_Round
    Comma_Same_Scale_No_Merge.Comma_Same_Scale_No_Merge
    Comma_Symbolic_First_Sector_Writer.Comma_Symbolic_Round_Physical
begin

text \<open>The literal child relation can fork, but every target has at most
one predecessor and every edge increases the value. Two physical paths
between fixed endpoints therefore have equal duration.\<close>

lemma comma_literal_same_endpoint_duration:
  assumes left: "comma_literal_path n source target"
    and right: "comma_literal_path m source target"
  shows "n = m"
proof -
  have bound: "j \<le> i" if a: "comma_literal_path i source target"
    and b: "comma_literal_path j source target" for i j
  proof (rule ccontr)
    assume "\<not> j \<le> i"
    then have lt: "i < j" by simp
    have loop: "comma_literal_path (j-i) source source"
      by (rule comma_literal_paths_common_target_share_suffix[OF a b less_imp_le[OF lt]])
    obtain child where edge: "comma_child source child"
      and rest: "comma_literal_path (j-i-1) child source"
      using loop by (cases rule: comma_literal_path.cases) (use lt in auto)
    have "child \<le> source" by (rule comma_literal_path_nondecreasing[OF rest])
    then show False using comma_child_strict_growth[OF edge] by simp
  qed
  show ?thesis by (rule antisym[OF bound[OF right left] bound[OF left right]])
qed

lemma comma_symbolic_weighted_sector_target:
  assumes admitted: "comma_round_admitted source"
  shows "germ_target (comma_sector_weighted_germ r source) =
    comma_decisive_sector_target r source"
proof -
  show ?thesis
    by (simp only: comma_decisive_sector_target_refines_fast[OF admitted]
        comma_fast_sector_target_correct comma_fast_sector_refines[OF admitted]
        comma_sector_weighted_germ_fields(2) snd_conv)
qed

lemma comma_symbolic_weighted_sector_duration:
  assumes admitted: "comma_round_admitted source" and exponent: "5 \<le> p"
  shows "comma_symbolic_sector_duration p source =
    comma_weight_evaluate p
      (germ_weight (comma_sector_weighted_germ (p mod 924) source))"
proof -
  let ?r = "p mod 924"
  let ?G = "comma_sector_weighted_germ ?r source"
  let ?t = "comma_decisive_sector_target ?r source"
  let ?d = "comma_symbolic_sector_duration p source"
  have weighted: "comma_round_weighted_prefix p ?r (germ_controls ?G)
      source ?t (comma_weight_evaluate p (germ_weight ?G))"
    using conjunct1[OF comma_sector_weighted_germ_refines[of p ?r source,
        unfolded comma_weighted_germ_source_refines_def]]
    by (simp only: comma_sector_weighted_germ_fields(1)
        comma_symbolic_weighted_sector_target[OF admitted])
  have phase: "?r mod 924 = p mod 924" by simp
  have cut: "0 \<le> ?d" by simp
  note paths = comma_symbolic_sector_cut_exact[OF admitted exponent cut]
  have physical: "comma_literal_path ?d (comma_chart_value p source) (comma_chart_value p ?t)"
    using comma_literal_path_append[OF conjunct1[OF paths] conjunct2[OF paths]] by simp
  show ?thesis
    by (rule comma_literal_same_endpoint_duration[OF physical
        comma_round_weighted_prefix_literal[OF weighted phase exponent admitted]])
qed

lemma comma_symbolic_weighted_round_target:
  assumes admitted: "comma_round_admitted source"
    and result: "comma_round_germ (p mod 924) source = (G,t,event)"
  shows "germ_target G = fst (snd (comma_symbolic_round_receipt p source))"
  using admitted result
proof (induction p source arbitrary: G t event
    rule: comma_symbolic_round_receipt.induct[case_names step])
  case (step p source)
  let ?r = "p mod 924"
  let ?P = "comma_sector_weighted_germ ?r source"
  let ?v = "germ_target ?P"
  let ?T = "comma_terminal_payload_at ?r ?v"
  let ?E = "comma_terminal_payload_weighted ?v ?T"
  let ?F = "comma_weighted_germ_then ?P ?E"
  have target: "?v = comma_decisive_sector_target ?r source"
    by (rule comma_symbolic_weighted_sector_target[OF step.prems(1)])
  obtain f delta h where near: "?v = Comma_Near f delta h"
    using comma_sector_target_is_near[OF step.prems(1), of ?r] by blast
  have move: "terminal_move ?T = comma_finite_step ?r ?v"
    by (simp add: near comma_terminal_event_germ_def Let_def)
  have packet: "comma_decisive_endpoint_packet ?r source = (?v, terminal_move ?T)"
    unfolding comma_decisive_endpoint_packet_def Let_def
    by (simp only: mod_mod_trivial comma_fast_step_correct target[symmetric] move)
  have sector: "comma_sector_control ?r source = (germ_controls ?P, ?v)"
    by (rule comma_sector_weighted_germ_fields)
  have valid_v: "comma_round_admitted ?v"
    using comma_weighted_germ_admitted_target[OF comma_sector_weighted_germ_refines]
      step.prems(1) by (simp only: comma_sector_weighted_germ_fields)
  show ?case
  proof (cases "terminal_move ?T")
    case (Comma_Next successor)
    have canonical: "comma_finite_step ?r ?v = Comma_Next successor"
      using move Comma_Next by simp
    have canonical_phase: "comma_finite_step (?r mod 924) ?v = Comma_Next successor"
      by (simp only: mod_mod_trivial canonical)
    have crossing: "comma_round_crossing ?v successor =
      (comma_move_kind (comma_sector_number ?v) (terminal_move ?T) = Comma_Power_Event)"
      using comma_terminal_event_crossing[of "?r mod 924" f delta h successor] Comma_Next
      by (simp only: near comma_terminal_payload_at.simps comma_sector_number.simps)
    have targetF: "germ_target ?F = successor"
      by (simp add: comma_weighted_germ_then_def comma_terminal_payload_weighted_def Comma_Next)
    show ?thesis
    proof (cases "comma_round_crossing ?v successor")
      case True
      then show ?thesis using step.prems packet Comma_Next crossing targetF
        by (subst (asm) comma_round_germ.simps; subst comma_symbolic_round_receipt.simps)
          (auto simp: Let_def)
    next
      case False
      have guard: "comma_sector_number source < comma_sector_number successor \<and>
          comma_sector_number successor \<le> 9"
        by (rule comma_sector_continue_increases[OF sector canonical_phase False])
      have valid_successor: "comma_round_admitted successor"
        by (rule comma_round_next_admitted[OF valid_v canonical])
      obtain H u e where tail: "comma_round_germ ?r successor = (H,u,e)"
        by (cases "comma_round_germ ?r successor") auto
      have IH: "germ_target H = fst (snd (comma_symbolic_round_receipt p successor))"
        using step.IH step.prems packet Comma_Next False valid_successor tail
        by (auto simp: Let_def)
      show ?thesis using step.prems packet Comma_Next crossing False guard tail IH
        by (subst (asm) comma_round_germ.simps; subst comma_symbolic_round_receipt.simps)
          (auto simp: Let_def comma_weighted_germ_then_def split: prod.splits)
    qed
  qed (use step.prems packet move near in
    \<open>subst (asm) comma_round_germ.simps; subst comma_symbolic_round_receipt.simps;
      auto simp: Let_def comma_weighted_germ_then_def comma_terminal_payload_weighted_def
        comma_event_target.simps split: prod.splits\<close>)+
qed

theorem comma_symbolic_weighted_round_duration:
  assumes admitted: "comma_round_admitted source" and exponent: "5 \<le> p"
    and result: "comma_round_germ (p mod 924) source = (G,t,event)"
  shows "fst (comma_symbolic_round_receipt p source) =
    comma_weight_evaluate p (germ_weight G)"
proof -
  have phase: "(p mod 924) mod 924 = p mod 924" by simp
  have physical: "comma_literal_path (fst (comma_symbolic_round_receipt p source))
      (comma_chart_value p source) (comma_chart_value p (germ_target G))"
    using comma_symbolic_round_receipt_physical[OF exponent admitted]
      comma_symbolic_weighted_round_target[OF admitted result] by simp
  show ?thesis
    by (rule comma_literal_same_endpoint_duration[OF physical
      comma_round_germ_literal[OF result phase exponent admitted]])
qed

ML \<open>
  val checked = @{thms comma_literal_same_endpoint_duration
    comma_symbolic_weighted_sector_target comma_symbolic_weighted_sector_duration
    comma_symbolic_weighted_round_target comma_symbolic_weighted_round_duration};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Symbolic weighted sector bridge" checked;
\<close>
end
