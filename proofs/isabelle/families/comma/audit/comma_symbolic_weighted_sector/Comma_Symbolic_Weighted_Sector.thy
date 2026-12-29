theory Comma_Symbolic_Weighted_Sector
  imports Comma_Weighted_Round.Comma_Weighted_Round
    Comma_Same_Scale_No_Merge.Comma_Same_Scale_No_Merge
    Comma_Source_Round_Descriptor.Comma_Source_Round_Descriptor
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
proof (induction "9-comma_sector_number source"
    arbitrary: source G t event rule: less_induct)
  case less
  let ?r = "p mod 924"
  let ?P = "comma_sector_weighted_germ ?r source"
  let ?v = "germ_target ?P"
  let ?T = "comma_terminal_payload_at ?r ?v"
  let ?E = "comma_terminal_payload_weighted ?v ?T"
  let ?F = "comma_weighted_germ_then ?P ?E"
  have target: "?v = comma_decisive_sector_target ?r source"
    by (rule comma_symbolic_weighted_sector_target[OF less.prems(1)])
  obtain f delta h where near: "?v = Comma_Near f delta h"
    using comma_sector_target_is_near[OF less.prems(1), of ?r] by blast
  have move: "terminal_move ?T = comma_finite_step ?r ?v"
    by (simp add: near comma_terminal_event_germ_def Let_def)
  have packet: "comma_decisive_endpoint_packet ?r source = (?v, terminal_move ?T)"
    unfolding comma_decisive_endpoint_packet_def Let_def
    by (simp only: mod_mod_trivial comma_fast_step_correct target[symmetric] move)
  have sector: "comma_sector_control ?r source = (germ_controls ?P, ?v)"
    by (rule comma_sector_weighted_germ_fields)
  have valid_v: "comma_round_admitted ?v"
    using comma_weighted_germ_admitted_target[OF comma_sector_weighted_germ_refines]
      less.prems(1) by (simp only: comma_sector_weighted_germ_fields)
  note equation = comma_round_germ.simps[of ?r source]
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
      have power: "comma_move_kind (comma_sector_number ?v) (Comma_Next successor) = Comma_Power_Event"
        using crossing True by (simp add: Comma_Next)
      have selected: "(?F,?v,Comma_Round_Cross successor) = (G,t,event)"
        using less.prems(2)
        by (simp only: equation Let_def Comma_Next comma_finite_move.case power if_True HOL.simp_thms)
      have head: "G = ?F" using arg_cong[OF selected[symmetric], where f=fst] by (simp only: fst_conv)
      show ?thesis
        by (subst comma_symbolic_round_receipt.simps)
          (simp add: less.prems(1) packet Comma_Next True Let_def head targetF)
    next
      case False
      have not_power: "comma_move_kind (comma_sector_number ?v) (Comma_Next successor) \<noteq> Comma_Power_Event"
        using crossing False by (simp add: Comma_Next)
      have guard: "comma_sector_number source < comma_sector_number successor \<and>
          comma_sector_number successor \<le> 9"
        by (rule comma_sector_continue_increases[OF sector canonical_phase False])
      have valid_successor: "comma_round_admitted successor"
        by (rule comma_round_next_admitted[OF valid_v canonical])
      obtain H u e where tail: "comma_round_germ ?r successor = (H,u,e)"
        by (cases "comma_round_germ ?r successor") auto
      have decrease: "9-comma_sector_number successor < 9-comma_sector_number source"
        using guard by arith
      have ih: "germ_target H = fst (snd (comma_symbolic_round_receipt p successor))"
        by (rule less.hyps[OF decrease valid_successor tail])
      have selected: "(comma_weighted_germ_then ?F H,u,e) = (G,t,event)"
        using less.prems(2)
        by (simp only: equation Let_def Comma_Next comma_finite_move.case
          not_power if_False guard if_True tail prod.case HOL.simp_thms)
      have head: "G = comma_weighted_germ_then ?F H" using arg_cong[OF selected[symmetric], where f=fst] by (simp only: fst_conv)
      have endpoint: "germ_target G = germ_target H"
        by (simp add: head comma_weighted_germ_then_def)
      obtain n last outcome where tail_result:
          "comma_symbolic_round_receipt p successor = (n,last,outcome)"
        by (cases "comma_symbolic_round_receipt p successor") (auto split: prod.splits)
      show ?thesis
        by (subst comma_symbolic_round_receipt.simps)
          (simp add: less.prems(1) packet Comma_Next False Let_def tail_result endpoint ih)
    qed
  next
    case (Comma_Fork a d)
    have selected: "(?F,?v,Comma_Round_Fork a d) = (G,t,event)"
      using less.prems(2)
      by (simp only: equation Let_def Comma_Fork comma_finite_move.case)
    have head: "G = ?F" using arg_cong[OF selected[symmetric], where f=fst] by (simp only: fst_conv)
    have endpoint: "germ_target G = ?v"
      by (simp add: head comma_weighted_germ_then_def comma_terminal_payload_weighted_def Comma_Fork)
    show ?thesis
      by (subst comma_symbolic_round_receipt.simps)
        (simp add: less.prems(1) packet Comma_Fork Let_def endpoint)
  next
    case (Comma_Landmine d)
    have selected: "(?F,?v,Comma_Round_Landmine d) = (G,t,event)"
      using less.prems(2)
      by (simp only: equation Let_def Comma_Landmine comma_finite_move.case)
    have head: "G = ?F" using arg_cong[OF selected[symmetric], where f=fst] by (simp only: fst_conv)
    have endpoint: "germ_target G = ?v"
      by (simp add: head comma_weighted_germ_then_def comma_terminal_payload_weighted_def Comma_Landmine)
    show ?thesis
      by (subst comma_symbolic_round_receipt.simps)
        (simp add: less.prems(1) packet Comma_Landmine Let_def endpoint)
  next
    case Comma_Invalid
    have selected: "(?F,?v,Comma_Round_Invalid) = (G,t,event)"
      using less.prems(2)
      by (simp only: equation Let_def Comma_Invalid comma_finite_move.case)
    have head: "G = ?F" using arg_cong[OF selected[symmetric], where f=fst] by (simp only: fst_conv)
    have endpoint: "germ_target G = ?v"
      by (simp add: head comma_weighted_germ_then_def comma_terminal_payload_weighted_def Comma_Invalid)
    show ?thesis
      by (subst comma_symbolic_round_receipt.simps)
        (simp add: less.prems(1) packet Comma_Invalid Let_def endpoint)
  qed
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

text \<open>A canonical weighted round carries its all-exponent occurrence
certificate by construction. A consumer that has proved the round-germ
equation can derive this field rather than separately publish a raw witness.\<close>

lemma comma_round_germ_occurrence_certificate:
  assumes result: "comma_round_germ r source = (G,t,event)"
  shows "comma_occurrence_certificate r G"
proof (unfold comma_occurrence_certificate_def, intro allI impI)
  fix p
  assume phase: "r mod 924 = p mod 924"
    and admitted: "comma_round_admitted (germ_source G)"
  have source: "germ_source G = source"
    by (rule comma_round_germ_source[OF result])
  have valid: "comma_round_admitted source"
    using admitted source by simp
  show "comma_weighted_germ_source_refines p r G"
    by (rule comma_round_germ_refines[OF phase valid result])
qed

text \<open>This projection folds the already source-issued sector descriptor.
The sector count is a control count, not a physical duration. In particular,
the crossing edge is excluded from the legacy control prefix.\<close>

fun comma_descriptor_round_control ::
    "nat \<Rightarrow> comma_round_descriptor \<Rightarrow>
      nat \<times> comma_finite_position \<times> comma_round_result" where
  "comma_descriptor_round_control p (Comma_Descriptor_Stop source) =
    (let (n,t) = comma_sector_control (p mod 924) source;
         (_,move) = comma_decisive_endpoint_packet (p mod 924) source
     in (n,t,case move of Comma_Fork a d \<Rightarrow> Comma_Round_Fork a d
       | Comma_Landmine d \<Rightarrow> Comma_Round_Landmine d
       | _ \<Rightarrow> Comma_Round_Invalid))"
| "comma_descriptor_round_control p (Comma_Descriptor_Cross source successor) =
    (let (n,t) = comma_sector_control (p mod 924) source
     in (n,t,Comma_Round_Cross successor))"
| "comma_descriptor_round_control p (Comma_Descriptor_Next source successor tail) =
    (let (n,t) = comma_sector_control (p mod 924) source;
         (k,u,event) = comma_descriptor_round_control p tail
     in (Suc n+k,u,event))"

theorem comma_source_descriptor_round_control:
  assumes admitted: "comma_round_admitted source"
  shows "comma_descriptor_round_control p (comma_source_round_descriptor p source) =
    comma_round_close (p mod 924) source"
  using admitted
proof (induction p source rule: comma_source_round_descriptor.induct[case_names step])
  case (step p source)
  let ?r = "p mod 924"
  obtain n t where sector: "comma_sector_control ?r source = (n,t)"
    by (cases "comma_sector_control ?r source") auto
  have target: "t = comma_decisive_sector_target ?r source"
    by (simp only: comma_decisive_sector_target_refines_fast[OF step.prems]
        comma_fast_sector_target_correct comma_fast_sector_refines[OF step.prems]
        sector snd_conv)
  let ?move = "comma_finite_step ?r t"
  have packet: "comma_decisive_endpoint_packet ?r source = (t,?move)"
    by (simp only: comma_decisive_endpoint_packet_def Let_def
        target[symmetric] mod_mod_trivial comma_fast_step_correct)
  have valid_t: "comma_round_admitted t"
    by (rule comma_sector_control_admitted[OF step.prems sector])
  have close: "comma_round_close ?r source =
    (case comma_round_close ?r t of (k,u,e) \<Rightarrow> (n+k,u,e))"
    by (rule comma_sector_control_expand[OF sector])
  show ?case
  proof (cases "?move")
    case (Comma_Next successor)
    have admitted_next: "comma_round_admitted successor"
      by (rule comma_round_next_admitted[OF valid_t Comma_Next])
    show ?thesis
    proof (cases "comma_round_crossing t successor")
      case True
      have terminal: "comma_round_close ?r t = (0,t,Comma_Round_Cross successor)"
        by (subst comma_round_close.simps) (simp add: Comma_Next True)
      show ?thesis
        by (subst comma_source_round_descriptor.simps, subst close)
          (simp add: step.prems packet sector Comma_Next True terminal Let_def)
    next
      case False
      have ih: "comma_descriptor_round_control p (comma_source_round_descriptor p successor) =
          comma_round_close ?r successor"
        using step.IH step.prems packet Comma_Next False admitted_next by (auto simp: Let_def)
      obtain k u e where tail: "comma_round_close ?r successor = (k,u,e)"
        by (cases "comma_round_close ?r successor") auto
      have terminal: "comma_round_close ?r t = (Suc k,u,e)"
        by (simp only: comma_round_close.simps[of ?r t] mod_mod_trivial Comma_Next
            comma_finite_move.case False if_False tail Let_def prod.case)
      show ?thesis
        by (subst comma_source_round_descriptor.simps, subst close)
          (simp only: step.prems if_True packet Let_def prod.case Comma_Next
            comma_finite_move.case False if_False comma_descriptor_round_control.simps
            sector ih tail terminal add_Suc_shift)
    qed
  qed (use step.prems packet sector in
    \<open>subst comma_source_round_descriptor.simps; subst close;
      subst comma_round_close.simps[of ?r t]; simp add: Let_def\<close>)+
qed

ML \<open>
  val checked = @{thms comma_literal_same_endpoint_duration
    comma_symbolic_weighted_sector_target comma_symbolic_weighted_sector_duration
    comma_symbolic_weighted_round_target comma_symbolic_weighted_round_duration
    comma_round_germ_occurrence_certificate comma_source_descriptor_round_control};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Symbolic weighted sector bridge" checked;
\<close>
end
