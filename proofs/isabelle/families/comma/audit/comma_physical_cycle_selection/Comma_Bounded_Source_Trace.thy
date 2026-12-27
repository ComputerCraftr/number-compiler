theory Comma_Bounded_Source_Trace
  imports Comma_Physical_Cycle_Selection
begin

text \<open>A bounded physical literal source cannot cross decades forever.
Each actual crossing has positive literal duration.  This induction produces
the normalized decisive trace without a global semantic summary.\<close>

theorem comma_literal_bounded_source_point_trace:
  fixes position :: comma_finite_position and p B :: nat
  assumes exponent: "5 \<le> p" and admitted: "comma_round_admitted position"
    and normalized: "comma_round_delta position = 0"
    and bounded: "\<And>weight target. B \<le> weight \<Longrightarrow>
      \<not> comma_literal_path weight (comma_chart_value p position) target"
  shows "\<exists>crossings terminal. comma_source_point_trace (p mod 924) position crossings terminal"
  using exponent admitted normalized bounded
proof (induction B arbitrary: p position rule: less_induct)
  case (less B)
  obtain outcome where control: "comma_decisive_endpoint_round (p mod 924) position = outcome"
    by blast
  have phase: "p mod 924 < 924" by simp
  have normal: "(case outcome of
      Comma_Round_Cross child \<Rightarrow> (\<exists>x\<le>90. child = Comma_Entry 1 1 x)
    | Comma_Round_Fork a delta \<Rightarrow> delta = 0 \<and> 2 \<le> a \<and> a \<le> 9
    | Comma_Round_Landmine delta \<Rightarrow> delta = 0
    | Comma_Round_Invalid \<Rightarrow> False)"
    using comma_decisive_round_normalized[OF less.prems(2,3), of "p mod 924"] control by simp
  show ?case
  proof (cases outcome)
    case (Comma_Round_Fork a delta)
    have zero: "delta = 0" using normal Comma_Round_Fork by simp
    have step: "comma_decisive_endpoint_round (p mod 924) position = Comma_Round_Fork a 0"
      using control Comma_Round_Fork zero by simp
    have "comma_source_point_trace (p mod 924) position 0 (Comma_Terminal_Fork a)"
      by (rule comma_source_point_trace.fork[OF phase step])
    then show ?thesis by blast
  next
    case (Comma_Round_Landmine delta)
    have zero: "delta = 0" using normal Comma_Round_Landmine by simp
    have step: "comma_decisive_endpoint_round (p mod 924) position = Comma_Round_Landmine 0"
      using control Comma_Round_Landmine zero by simp
    have "comma_source_point_trace (p mod 924) position 0 Comma_Terminal_Landmine"
      by (rule comma_source_point_trace.landmine[OF phase step])
    then show ?thesis by blast
  next
    case (Comma_Round_Cross child)
    obtain x where x: "x \<le> 90" and child: "child = Comma_Entry 1 1 x"
      using normal Comma_Round_Cross by auto
    have step: "comma_decisive_endpoint_round (p mod 924) position =
        Comma_Round_Cross (Comma_Entry 1 1 x)"
      using control Comma_Round_Cross child by simp
    obtain duration endpoint where receipt:
      "comma_symbolic_round_receipt p position = (duration,endpoint,Comma_Round_Cross (Comma_Entry 1 1 x))"
      and path: "comma_literal_path duration (comma_chart_value p position) (comma_chart_value p endpoint)"
      by (rule comma_source_point_round_physical[OF less.prems(1,2) refl step]) blast
    have endpoint: "endpoint = Comma_Entry 1 1 x"
      by (rule comma_point_cross_receipt_terminal[OF less.prems(2,1) receipt])
    have below: "comma_chart_value p position < 10 ^ (Suc p)"
    proof (cases position)
      case (Comma_Entry f delta offset)
      have bounds: "1 \<le> f" "f \<le> 9" "offset \<le> 98" "delta = 0"
        using less.prems(2,3) Comma_Entry by simp_all
      show ?thesis using comma_sector_decade_bounds(2)
        [OF comma_entry_chart_checked_sector[OF bounds(1,2) less.prems(1) bounds(3), of delta]]
        by (simp only: Comma_Entry bounds(4) add.right_neutral)
    next
      case (Comma_Near f delta H)
      have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> H" "H \<le> 540" "delta = 0"
        using less.prems(2,3) Comma_Near by simp_all
      show ?thesis using comma_sector_decade_bounds(2)
        [OF comma_near_chart_checked_sector[OF bounds(1,2) less.prems(1) bounds(3,4), of delta]]
        by (simp only: Comma_Near bounds(5) add.right_neutral)
    qed
    have positive: "0 < duration"
    proof (rule ccontr)
      assume "\<not> 0 < duration"
      then have zero: "duration = 0" by simp
      have equal: "comma_chart_value p position = comma_chart_value p endpoint"
        using path[unfolded zero] by (cases rule: comma_literal_path.cases) simp
      have upper: "10 ^ (Suc p) \<le> comma_chart_value p endpoint"
        by (simp add: endpoint comma_chart_value_def)
      show False using below equal upper by arith
    qed
    have short: "duration < B"
    proof (rule ccontr)
      assume "\<not> duration < B"
      then have "B \<le> duration" by arith
      then show False using less.prems(4)[of duration "comma_chart_value p endpoint"] path by blast
    qed
    have path': "comma_literal_path duration (comma_chart_value p position)
        (comma_chart_value (Suc p) (Comma_Entry 1 0 x))"
      using path endpoint by (simp add: comma_chart_value_def)
    have child_bound: "\<not> comma_literal_path weight
        (comma_chart_value (Suc p) (Comma_Entry 1 0 x)) target"
      if "B-duration \<le> weight" for weight target
    proof
      assume tail: "comma_literal_path weight
        (comma_chart_value (Suc p) (Comma_Entry 1 0 x)) target"
      have combined: "comma_literal_path (duration+weight) (comma_chart_value p position) target"
        by (rule comma_literal_path_append[OF path' tail])
      have "B \<le> duration+weight" using short that by arith
      then show False using less.prems(4)[of "duration+weight" target] combined by blast
    qed
    have smaller: "B-duration < B" using positive short by arith
    have exp: "5 \<le> Suc p" using less.prems(1) by simp
    have adm: "comma_round_admitted (Comma_Entry 1 0 x)" using x by simp
    have norm: "comma_round_delta (Comma_Entry 1 0 x) = 0" by simp
    obtain prior terminal where tail:
      "comma_source_point_trace (Suc p mod 924) (Comma_Entry 1 0 x) prior terminal"
      using less.IH[OF smaller exp adm norm child_bound] by blast
    have shifted: "(p mod 924 + 1) mod 924 = Suc p mod 924"
      using mod_Suc_eq[of p 924] by simp
    have result: "comma_source_point_trace (p mod 924) position (Suc prior) terminal"
      by (rule comma_source_point_trace.cross[OF phase x step]) (use tail shifted in simp)
    show ?thesis using result by blast
  next
    case Comma_Round_Invalid
    then show ?thesis using normal by simp
  qed
qed

corollary comma_literal_bounded_boundary_macro_defined:
  fixes q :: comma_boundary_state
  assumes valid: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "p mod 924 = snd (snd q)"
    and bounded: "\<And>weight target. B \<le> weight \<Longrightarrow>
      \<not> comma_literal_path weight (comma_boundary_value q p) target"
  shows "comma_semantic_macro_defined q"
proof -
  have admitted: "comma_round_admitted (comma_finite_initial q)"
    and normal: "comma_round_delta (comma_finite_initial q) = 0"
    using valid by (cases q; auto simp: comma_finite_initial_def comma_boundary_valid_def)+
  have chart_eq: "comma_chart_value p (comma_finite_initial q) = comma_boundary_value q p"
    by (rule comma_chart_initial_refines_boundary[OF valid])
  have limit: "\<not> comma_literal_path weight (comma_chart_value p (comma_finite_initial q)) target"
    if "B \<le> weight" for weight target using bounded[OF that] chart_eq by simp
  have traced: "\<exists>crossings terminal.
      comma_source_point_trace (p mod 924) (comma_finite_initial q) crossings terminal"
    by (rule comma_literal_bounded_source_point_trace[where B=B, OF exponent admitted normal])
       (rule limit, assumption)
  obtain crossings terminal where trace:
    "comma_source_point_trace (snd (snd q)) (comma_finite_initial q) crossings terminal"
    using traced[unfolded phase] by blast
  show ?thesis by (rule comma_source_trace_total_boundary(1)[OF valid trace])
qed

text \<open>Each semantic child of a defined fork has a strictly positive
physical path.  The inherited literal bound is therefore a well-founded
measure for both ordered branches, without a global macro-domain premise.\<close>

theorem comma_literal_bounded_boundary_terminates:
  fixes q :: comma_boundary_state and p B :: nat
  assumes valid: "comma_boundary_valid q" and exponent: "5 \<le> p"
    and phase: "p mod 924 = snd (snd q)"
    and bounded: "\<And>weight target. B \<le> weight \<Longrightarrow>
      \<not> comma_literal_path weight (comma_boundary_value q p) target"
  shows "comma_all_branches_terminate comma_semantic_total_children q"
  using valid exponent phase bounded
proof (induction B arbitrary: q p rule: less_induct)
  case (less B)
  have defined: "comma_semantic_macro_defined q"
    by (rule comma_literal_bounded_boundary_macro_defined[where B=B, OF less.prems(1,2,3)])
       (rule less.prems(4), assumption)
  show ?case
  proof (cases "comma_semantic_total_children q = []")
    case True
    then show ?thesis by (rule comma_all_branches_terminate.terminal)
  next
    case False
    show ?thesis
    proof (rule comma_all_branches_terminate.branch[where children=comma_semantic_total_children and q=q, OF False])
      fix child
      assume child: "child \<in> set (comma_semantic_total_children q)"
      have valid_child: "comma_boundary_valid child"
        using comma_semantic_total_children_valid[OF defined less.prems(1)] child by blast
      obtain a d where fork: "comma_semantic_total_macro q = Comma_Fork_At a d"
        using child by (cases "comma_semantic_total_macro q")
          (auto simp: comma_semantic_total_children_def)
      obtain duration where positive: "0 < duration" and path:
        "comma_literal_path duration (comma_boundary_value q p) (comma_boundary_value child (p+d))"
        using comma_semantic_macro_selected_literal_path(1)
          [OF defined less.prems(1,2,3) fork child] by blast
      have child_phase: "(p+d) mod 924 = snd (snd child)"
        by (rule comma_semantic_macro_selected_literal_path(2)
          [OF defined less.prems(1,2,3) fork child])
      have short: "duration < B"
      proof (rule ccontr)
        assume "\<not> duration < B"
        then have "B \<le> duration" by arith
        then show False using less.prems(4)[of duration "comma_boundary_value child (p+d)"] path by blast
      qed
      have child_bound: "\<not> comma_literal_path weight (comma_boundary_value child (p+d)) target"
        if "B-duration \<le> weight" for weight target
      proof
        assume tail: "comma_literal_path weight (comma_boundary_value child (p+d)) target"
        have combined: "comma_literal_path (duration+weight) (comma_boundary_value q p) target"
          by (rule comma_literal_path_append[OF path tail])
        have "B \<le> duration+weight" using short that by arith
        then show False using less.prems(4)[of "duration+weight" target] combined by blast
      qed
      have smaller: "B-duration < B" using positive short by arith
      have exp: "5 \<le> p+d" using less.prems(2) by arith
      show "comma_all_branches_terminate comma_semantic_total_children child"
        by (rule less.IH[OF smaller valid_child exp child_phase])
           (rule child_bound, assumption)
    qed
  qed
qed

ML \<open>
  val checked = @{thms comma_literal_bounded_source_point_trace
    comma_literal_bounded_boundary_macro_defined comma_literal_bounded_boundary_terminates};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Bounded source trace" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted bounded source trace";
\<close>
end
