theory Comma_Symbolic_Round_Unique
  imports Comma_Symbolic_First_Sector_Writer.Comma_Symbolic_Round_Cut
    Comma_Source_Action_Writer_Bridge.Comma_Source_Round_Writer
    Comma_Literal_Unique.Comma_Literal_Unique
begin

text \<open>Every literal step before the decisive round endpoint has a
singleton child set. The Entry cycle and the strict Near germ certify this
directly from the source arithmetic.\<close>

lemma comma_symbolic_near_next_unique:
  assumes sector: "1 \<le> f" "f \<le> 9" and exponent: "5 \<le> p"
    and headroom: "1 \<le> h" "h \<le> 540"
    and step: "comma_finite_step (p mod 924) (Comma_Near f delta h) = Comma_Next successor"
  shows "comma_unique_literal_path 1 (comma_chart_value p (Comma_Near f delta h))
    (comma_chart_value p successor)"
proof -
  let ?source = "comma_chart_value p (Comma_Near f delta h)"
  let ?target = "comma_chart_value p successor"
  have bounds: "comma_sector f (p+delta) ?source"
    by (rule comma_near_chart_checked_sector[OF sector exponent headroom])
  have large: "2 \<le> p+delta" using exponent by simp
  have child: "comma_child ?source v \<longleftrightarrow> v = ?target" for v
    using comma_large_children_complete[OF bounds large, of v]
      comma_near_chart_next_literal(3)[OF sector exponent headroom step] by simp
  have "comma_unique_literal_path (Suc 0) ?source ?target"
    by (rule comma_unique_literal_path.step[OF child comma_unique_literal_path.zero])
  then show ?thesis by simp
qed

lemma comma_symbolic_near_prefix_unique:
  assumes sector: "1 \<le> f" "f \<le> 9" and exponent: "5 \<le> p"
    and headroom: "1 \<le> h" "h \<le> 540"
    and prefix: "comma_near_prefix n f h t"
  shows "comma_unique_literal_path n (comma_chart_value p (Comma_Near f delta h))
    (comma_chart_value p (Comma_Near f delta t))"
  using prefix headroom
proof (induction n arbitrary: h)
  case 0
  then show ?case by (simp add: comma_unique_literal_path.zero)
next
  case (Suc n)
  obtain u where successor: "comma_finite_step 0 (Comma_Near f 0 h) = Comma_Next (Comma_Near f 0 u)"
    and rest: "comma_near_prefix n f u t" using Suc.prems(1) by auto
  have bound: "1 \<le> u" "u \<le> 540"
    using successor comma_near_internal_iff[OF sector Suc.prems(2,3), of u] Suc.prems(3)
    by (cases "f < 9"; simp; arith)+
  have physical: "comma_finite_step (p mod 924) (Comma_Near f delta h) =
      Comma_Next (Comma_Near f delta u)"
    using comma_near_step_delta_transport[where source="p mod 924" and f=f
      and delta=0 and k=delta and headroom=h and other=0] successor by simp
  note head = comma_symbolic_near_next_unique[OF sector exponent Suc.prems(2,3) physical]
  note tail = Suc.IH[OF rest bound]
  show ?case using comma_unique_literal_path_append[OF head tail] by simp
qed

lemma comma_symbolic_sector_unique:
  assumes source: "comma_round_admitted source" and exponent: "5 \<le> p"
  shows "comma_unique_literal_path (comma_symbolic_sector_duration p source)
      (comma_chart_value p source)
      (comma_chart_value p (comma_decisive_sector_target (p mod 924) source))"
proof (cases source)
  case (Comma_Entry f delta offset)
  let ?source = "Comma_Entry f delta offset"
  let ?h = "comma_finite_headroom f (p mod 924) delta offset"
  let ?steps = "((10^(p+delta)-offset-?h) div comma_finite_period f (offset mod 10)) * comma_cycle_length f"
  have digit: "1 \<le> f" "f \<le> 9" and offset: "offset \<le> 98"
    using source Comma_Entry by simp_all
  obtain elapsed target event where packet:
    "comma_source_first_sector f p delta offset = (elapsed,target,event)"
    by (cases "comma_source_first_sector f p delta offset") auto
  note facts = comma_source_first_sector_source[OF digit exponent offset packet]
  let ?origin = "comma_chart_value p ?source"
  have unique_edges: "comma_child (comma_fixed_iter f j ?origin) v \<longleftrightarrow>
      v = comma_fixed_iter f (Suc j) ?origin" if "j < ?steps" for j v
    using comma_entry_chart_exact_literal_path(5)[OF digit exponent offset, where delta=delta] that
    by blast
  have points: "comma_unique_literal_path ?steps ?origin (comma_fixed_iter f ?steps ?origin)"
  proof -
    have path: "comma_unique_literal_path ?steps (comma_fixed_iter f 0 ?origin)
        (comma_fixed_iter f ?steps ?origin)"
      by (rule comma_unique_literal_path_from_points) (rule unique_edges)
    show ?thesis using path by (simp only: comma_fixed_iter.simps(1))
  qed
  have literal: "comma_literal_path ?steps ?origin (comma_chart_value p (Comma_Near f delta ?h))"
    by (rule comma_entry_chart_exact_literal_path(4)[OF digit exponent offset, where delta=delta])
  have endpoint: "comma_chart_value p (Comma_Near f delta ?h) = comma_fixed_iter f ?steps ?origin"
    by (rule comma_unique_literal_path_endpoint[OF points literal])
  have head: "comma_unique_literal_path ?steps ?origin (comma_chart_value p (Comma_Near f delta ?h))"
    using points by (simp only: endpoint)
  have bound: "1 \<le> ?h" "?h \<le> 540"
    using comma_finite_entry_headroom_admitted[OF digit exponent offset, of delta] by simp_all
  note tail = comma_symbolic_near_prefix_unique[OF digit exponent bound facts(3), where delta=delta]
  have target: "comma_decisive_sector_target (p mod 924) ?source = Comma_Near f delta target"
    using comma_symbolic_decisive_entry_packet(1)[OF digit exponent offset packet, of 0]
    by (simp add: comma_decisive_endpoint_packet_def Let_def split: prod.splits)
  show ?thesis
    using comma_unique_literal_path_append[OF head tail] facts(1) packet target
    by (simp add: Comma_Entry)
next
  case (Comma_Near f delta h)
  have sector: "1 \<le> f" "f \<le> 9" and headroom: "1 \<le> h" "h \<le> 540"
    using source Comma_Near by simp_all
  obtain n t where packet: "comma_near_closed_germ f h = (n,t)"
    by (cases "comma_near_closed_germ f h") auto
  note prefix = comma_near_closed_refines(1)[OF sector headroom packet]
  show ?thesis
    using comma_symbolic_near_prefix_unique[OF sector exponent headroom prefix, where delta=delta]
    by (simp add: Comma_Near packet comma_decisive_sector_target.simps)
qed

theorem comma_symbolic_round_receipt_unique:
  assumes exponent: "5 \<le> p" and source: "comma_round_admitted source"
  shows "comma_unique_literal_path (fst (comma_symbolic_round_receipt p source))
      (comma_chart_value p source)
      (comma_chart_value p (fst (snd (comma_symbolic_round_receipt p source))))"
  using source exponent
proof (induction p source rule: comma_symbolic_round_receipt.induct[case_names round])
  case (round p source)
  obtain target move where packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,move)"
    by (cases "comma_decisive_endpoint_packet (p mod 924) source") auto
  have target: "target = comma_decisive_sector_target (p mod 924) source"
    using packet by (simp add: comma_decisive_endpoint_packet_def Let_def)
  have prefix: "comma_unique_literal_path (comma_symbolic_sector_duration p source)
      (comma_chart_value p source) (comma_chart_value p target)"
    using comma_symbolic_sector_unique[OF round.prems] by (simp only: target)
  show ?case
  proof (cases move)
    case (Comma_Next successor)
    have admitted: "comma_round_admitted target" "comma_round_admitted successor"
      using comma_symbolic_decisive_next_physical(1,2)[OF round.prems,
        of target successor] packet Comma_Next by simp_all
    have near: "\<exists>f delta h. target = Comma_Near f delta h"
    proof (cases source)
      case (Comma_Entry f delta x)
      have "comma_round_admitted (Comma_Entry f delta x)" using round.prems(1) Comma_Entry by simp
      from comma_decisive_entry_target_diagonal[OF this, of "p mod 924"] target Comma_Entry
      show ?thesis by blast
    next
      case (Comma_Near f delta h)
      then show ?thesis using target by (simp add: comma_decisive_sector_target.simps)
    qed
    obtain f delta h where near: "target = Comma_Near f delta h" using near by blast
    have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
      using admitted(1) near by simp_all
    have next_packet: "comma_decisive_endpoint_packet (p mod 924) source = (target,Comma_Next successor)"
      using packet Comma_Next by (simp only: Comma_Next)
    have finite: "comma_finite_step (p mod 924) target = Comma_Next successor"
      using next_packet by (auto simp: comma_decisive_endpoint_packet_def Let_def comma_fast_step_correct)
    have step: "comma_finite_step (p mod 924) (Comma_Near f delta h) = Comma_Next successor"
      using finite by (simp only: near)
    have edge: "comma_unique_literal_path 1 (comma_chart_value p target) (comma_chart_value p successor)"
      using comma_symbolic_near_next_unique[OF bounds(1,2) round.prems(2) bounds(3,4) step]
      by (simp only: near)
    have head: "comma_unique_literal_path (Suc (comma_symbolic_sector_duration p source))
        (comma_chart_value p source) (comma_chart_value p successor)"
      using comma_unique_literal_path_append[OF prefix edge] by simp
    show ?thesis
    proof (cases "comma_round_crossing target successor")
      case True
      have receipt: "comma_symbolic_round_receipt p source =
           (Suc (comma_symbolic_sector_duration p source),successor,Comma_Round_Cross successor)"
        using round.prems next_packet True
        by (subst comma_symbolic_round_receipt.simps) (simp add: Let_def)
      show ?thesis using head by (simp only: receipt fst_conv snd_conv)
    next
      case False
      obtain duration endpoint result where tail:
        "comma_symbolic_round_receipt p successor = (duration,endpoint,result)"
        by (cases "comma_symbolic_round_receipt p successor") auto
      have suffix: "comma_unique_literal_path duration (comma_chart_value p successor) (comma_chart_value p endpoint)"
        using round.IH round.prems packet Comma_Next False admitted(2) tail by (auto simp: Let_def)
      note joined = comma_unique_literal_path_append[OF head suffix]
      have receipt: "comma_symbolic_round_receipt p source =
           (Suc (comma_symbolic_sector_duration p source)+duration,endpoint,result)"
        using round.prems next_packet False tail
        by (subst comma_symbolic_round_receipt.simps) (simp add: Let_def)
      show ?thesis using joined by (simp only: receipt fst_conv snd_conv)
    qed
  qed (use prefix round.prems packet in
    \<open>subst comma_symbolic_round_receipt.simps; simp add: Let_def\<close>)+
qed

lemma comma_unique_literal_suffix_after_cut:
  assumes literal: "comma_literal_path j source point"
    and unique: "comma_unique_literal_path total_steps source endpoint"
    and cut: "j \<le> total_steps"
  shows "comma_unique_literal_path (total_steps-j) point endpoint"
  using literal unique cut
proof (induction arbitrary: total_steps endpoint rule: comma_literal_path.induct)
  case (zero source)
  then show ?case by simp
next
  case (step source visited j point)
  then obtain remaining where total_steps: "total_steps = Suc remaining"
    by (cases total_steps) auto
  obtain successor where edge: "\<And>v. comma_child source v \<longleftrightarrow> v = successor"
    and rest: "comma_unique_literal_path remaining successor endpoint"
    using step.prems(1) total_steps by (cases rule: comma_unique_literal_path.cases) auto
  have successor: "visited = successor" using edge[of visited] step.hyps(1) by simp
  have rest': "comma_unique_literal_path remaining visited endpoint"
    using rest successor by simp
  have bound: "j \<le> remaining" using step.prems(2) total_steps by simp
  show ?case using step.IH[OF rest' bound] total_steps by simp
qed

theorem comma_symbolic_round_point_unique_edge:
  assumes exponent: "5 \<le> p" and source: "comma_round_admitted source"
    and cut: "i < fst (comma_symbolic_round_receipt p source)"
  shows "comma_child (comma_symbolic_round_point p source i) target \<longleftrightarrow>
    target = comma_symbolic_round_point p source (Suc i)"
proof -
  let ?receipt = "comma_symbolic_round_receipt p source"
  let ?origin = "comma_chart_value p source"
  let ?point = "comma_symbolic_round_point p source i"
  have small: "i \<le> fst ?receipt" using cut by simp
  have large: "Suc i \<le> fst ?receipt" using cut by simp
  have prefix: "comma_literal_path i ?origin ?point"
    using comma_symbolic_round_cut_exact[OF source exponent small] by simp
  have successor: "comma_literal_path (Suc i) ?origin (comma_symbolic_round_point p source (Suc i))"
    using comma_symbolic_round_cut_exact[OF source exponent large] by simp
  note unique = comma_symbolic_round_receipt_unique[OF exponent source]
  have suffix: "comma_unique_literal_path (fst ?receipt-i) ?point (comma_chart_value p (fst (snd ?receipt)))"
    by (rule comma_unique_literal_suffix_after_cut[OF prefix unique small])
  have positive: "0 < fst ?receipt-i" using cut by simp
  obtain successor where edge: "\<And>v. comma_child ?point v \<longleftrightarrow> v = successor"
    using suffix positive by (cases rule: comma_unique_literal_path.cases) auto
  have joined: "comma_literal_path (Suc i) ?origin successor"
    by (rule comma_literal_path_snoc[OF prefix]) (simp only: edge)
  obtain endpoint where unique_prefix: "comma_unique_literal_path (Suc i) ?origin endpoint"
    using comma_unique_literal_path_prefix[OF unique large] by blast
  have "successor = endpoint" using comma_unique_literal_path_endpoint[OF unique_prefix joined] .
  moreover have "comma_symbolic_round_point p source (Suc i) = endpoint"
    using comma_unique_literal_path_endpoint[OF unique_prefix successor] .
  ultimately show ?thesis using edge[of target] by simp
qed

lemma comma_source_writer_atom_unique:
  assumes admitted: "comma_source_writer_admitted state"
  shows "comma_unique_literal_path (comma_writer_duration comma_source_round_writer state)
    (comma_source_writer_value state)
    (comma_source_writer_value (comma_writer_advance comma_source_round_writer state))"
proof -
  obtain p source status where state: "state = (p,source,status)" by (cases state) auto
  show ?thesis
  proof (cases status)
    case (Some terminal)
    then show ?thesis
      by (simp add: state comma_source_round_writer_def comma_unique_literal_path.zero)
  next
    case None
    have p: "5 \<le> p" and source: "comma_round_admitted source"
      using admitted by (simp_all add: state comma_source_writer_admitted_def)
    let ?receipt = "comma_symbolic_round_receipt p source"
    let ?elapsed = "fst ?receipt"
    let ?endpoint = "comma_chart_value p (fst (snd ?receipt))"
    have elapsed: "comma_writer_duration comma_source_round_writer state = ?elapsed"
      by (simp add: state None comma_source_round_writer_def)
    have actual_endpoint: "comma_symbolic_round_point p source ?elapsed = ?endpoint"
      using comma_symbolic_round_cut_exact[OF source p le_refl]
      by (auto elim: comma_literal_path.cases)
    note writer = comma_source_round_writer_sound[unfolded comma_symbolic_writer_action_sound_def, rule_format, OF admitted]
    note last = conjunct1[OF conjunct2[OF conjunct2[OF writer]]]
    have point: "comma_writer_point comma_source_round_writer state ?elapsed = ?endpoint"
      using actual_endpoint by (simp add: state None comma_source_round_writer_def)
    have endpoint: "comma_source_writer_value (comma_writer_advance comma_source_round_writer state) = ?endpoint"
      using last[symmetric] point by (simp only: elapsed)
    have initial: "comma_source_writer_value state = comma_chart_value p source"
      by (simp only: state comma_source_writer_value_def prod.case)
    show ?thesis using comma_symbolic_round_receipt_unique[OF p source]
      by (simp only: elapsed endpoint initial)
  qed
qed

theorem comma_source_writer_dyadic_unique:
  fixes k :: nat
  assumes admitted: "comma_source_writer_admitted state"
  defines "action \<equiv> comma_symbolic_writer_dyadic k comma_source_round_writer"
  shows "comma_unique_literal_path (comma_writer_duration action state)
    (comma_source_writer_value state) (comma_source_writer_value (comma_writer_advance action state))"
  using admitted unfolding action_def
proof (induction k arbitrary: state)
  case 0
  then show ?case by (simp only: comma_symbolic_writer_dyadic.simps comma_source_writer_atom_unique)
next
  case (Suc k)
  let ?half = "comma_symbolic_writer_dyadic k comma_source_round_writer"
  let ?middle = "comma_writer_advance ?half state"
  have sound: "comma_symbolic_writer_action_sound comma_source_writer_value comma_source_writer_admitted ?half"
    by (rule comma_symbolic_writer_dyadic_sound[OF comma_source_round_writer_sound])
  have middle: "comma_source_writer_admitted ?middle"
    by (rule conjunct1[OF sound[unfolded comma_symbolic_writer_action_sound_def, rule_format, OF Suc.prems]])
  show ?case
    using comma_unique_literal_path_append[OF Suc.IH[OF Suc.prems] Suc.IH[OF middle]]
    by (simp only: comma_symbolic_writer_dyadic.simps Let_def comma_symbolic_writer_then_def
        comma_symbolic_writer_action.select_convs)
qed

ML \<open>
  val checked = @{thms comma_symbolic_sector_unique comma_symbolic_round_receipt_unique
    comma_unique_literal_suffix_after_cut comma_symbolic_round_point_unique_edge
    comma_source_writer_atom_unique comma_source_writer_dyadic_unique};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source-issued unique literal rounds" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Unique literal rounds"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
