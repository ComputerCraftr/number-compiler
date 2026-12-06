theory Comma_Chart_Fragment
  imports Comma_Chart_Bridge.Comma_Chart_Refinement
    Comma_Literal_Unique.Comma_Literal_Unique
begin


text \<open>Partial selection within an admitted Entry block.  A selected
literal index is split into complete cyclic phases and a remainder smaller
than one phase; the latter is at most nine edges.\<close>

lemma comma_partial_cycle_arithmetic:
  fixes j L f k P :: nat
  assumes positive: "0 < L"
    and closes: "10 dvd L * f"
    and displacement:
      "P = comma_period_displacement f (k mod 10) L"
  shows "comma_fixed_iter f j k =
    k + (j div L) * P +
      comma_period_displacement f (k mod 10) (j mod L)"
proof -
  have split: "j = (j div L) * L + j mod L"
    using positive by (simp add: div_mult_mod_eq)
  have repeated: "comma_period_displacement f (k mod 10)
      ((j div L) * L + j mod L) =
      (j div L) * P +
        comma_period_displacement f (k mod 10) (j mod L)"
    using comma_period_displacement_repeated
      [OF closes, of "k mod 10" "j div L" "j mod L"]
    by (simp only: displacement)
  show ?thesis using comma_fixed_iter_displacement[of f j k]
    repeated split by simp
qed

lemma comma_cycle_length_at_most_ten:
  assumes "1 \<le> f" "f \<le> 9"
  shows "comma_cycle_length f \<le> 10"
  using assms by (auto simp: comma_cycle_length_def)

lemma comma_admitted_entry_has_positive_cycles:
  fixes f p delta offset H P h c :: nat
  assumes f: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p"
    and offset: "offset \<le> 98"
  defines "H \<equiv> 10 ^ (p + delta) - offset"
    and "P \<equiv> comma_finite_period f (offset mod 10)"
    and "h \<equiv> comma_finite_headroom f (p mod 924) delta offset"
    and "c \<equiv> (H - h) div P"
  shows "0 < c"
proof -
  have catalog: "P \<in> comma_cycle_displacements"
    using comma_finite_period_in_catalog f
    by (auto simp: P_def)
  have Pbound: "0 < P" "P \<le> 540"
    using catalog by (auto simp: comma_cycle_displacements_def)
  let ?e = "comma_finite_guard_extra f"
  have e_bound: "?e \<le> 1"
    by (simp add: comma_finite_guard_extra_def)
  have scale: "100000 \<le> (10::nat) ^ (p + delta)"
  proof -
    have "(10::nat) ^ 5 \<le> 10 ^ (p + delta)"
      by (rule power_increasing) (use exponent in auto)
    then show ?thesis by simp
  qed
  have Hbound: "99902 \<le> H"
    using scale offset by (simp add: H_def; arith)
  have hformula: "h = 1 + ?e + (H - (1 + ?e)) mod P"
    using comma_finite_headroom_reduced[OF f exponent offset,
      of delta]
    by (simp add: h_def H_def P_def Let_def)
  have remainder: "(H - (1 + ?e)) mod P < P"
    using Pbound by simp
  have hbound: "h \<le> P + 2"
    using hformula remainder e_bound by arith
  have enough: "P \<le> H - h"
    using Hbound hbound Pbound by arith
  have "P div P \<le> (H - h) div P"
    using enough by (rule div_le_mono)
  then show ?thesis using Pbound by (simp add: c_def)
qed

theorem comma_admitted_entry_partial_selection:
  fixes f p delta offset k H P h L c j :: nat
  assumes f: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p"
    and offset: "offset \<le> 98"
    and j: "j \<le> ((10 ^ (p + delta) - offset -
      comma_finite_headroom f (p mod 924) delta offset) div
      comma_finite_period f (offset mod 10)) * comma_cycle_length f"
  defines "k \<equiv> comma_chart_value p (Comma_Entry f delta offset)"
    and "H \<equiv> 10 ^ (p + delta) - offset"
    and "P \<equiv> comma_finite_period f (offset mod 10)"
    and "h \<equiv> comma_finite_headroom f (p mod 924) delta offset"
    and "L \<equiv> comma_cycle_length f"
    and "c \<equiv> (H - h) div P"
  shows "j mod L < L"
    "j mod L < 10"
    "j div L \<le> c"
    "0 < c"
    "comma_finite_next_weight p (Comma_Entry f delta offset) = c * L"
    "comma_fixed_iter f j k =
      k + (j div L) * P +
        comma_period_displacement f (offset mod 10) (j mod L)"
    "comma_literal_path j k (comma_fixed_iter f j k)"
proof -
  have bound: "j \<le> c * L"
    using j by (simp add: H_def P_def h_def L_def c_def)
  have length: "0 < L" and closes: "10 dvd L * f"
    using comma_cycle_length_admitted[OF f]
    by (simp_all add: L_def)
  have length_bound: "L \<le> 10"
    using comma_cycle_length_at_most_ten[OF f] by (simp add: L_def)
  have remainder: "j mod L < L" using length by simp
  then show "j mod L < L" .
  show "j mod L < 10" using remainder length_bound by arith
  have quotient: "j div L \<le> c"
  proof -
    have "j div L \<le> (c * L) div L"
      using bound by (rule div_le_mono)
    then show ?thesis using length by simp
  qed
  then show "j div L \<le> c" .
  show "0 < c"
    using comma_admitted_entry_has_positive_cycles[OF f exponent offset,
      of delta]
    by (simp add: H_def P_def h_def c_def)
  show "comma_finite_next_weight p (Comma_Entry f delta offset) = c * L"
    using comma_entry_chart_exact_literal_path(2)
      [OF f exponent offset, of delta]
    by (simp add: k_def H_def P_def h_def L_def c_def)
  have digit: "k mod 10 = offset mod 10"
    using comma_entry_chart_digit[of p f delta offset] exponent
    by (simp add: k_def)
  have displacement: "P = comma_period_displacement f (k mod 10) L"
    using comma_finite_period_refines[OF f, of "offset mod 10"] digit
    by (simp add: P_def L_def)
  show "comma_fixed_iter f j k =
      k + (j div L) * P +
        comma_period_displacement f (offset mod 10) (j mod L)"
    using comma_partial_cycle_arithmetic[OF length closes displacement,
      of j] digit by simp
  have edges: "\<forall>n<c * L. comma_child (comma_fixed_iter f n k)
      (comma_fixed_iter f (Suc n) k)"
    using comma_entry_chart_exact_literal_path(5)
      [OF f exponent offset, of delta]
    by (simp add: k_def H_def P_def h_def L_def c_def)
  show "comma_literal_path j k (comma_fixed_iter f j k)"
    using comma_fixed_iter_literal_path[OF edges] bound by blast
qed



text \<open>A chart fragment has an exact literal point at every position in
its emitted weight.  The Entry case uses the proved phase-cycle formula;
the Near case has at most one physical edge.  This predicate records the
local refinement obligation, not another executable transition system.\<close>

fun comma_chart_fragment_point ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_position
    \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_chart_fragment_point p (Comma_Entry f delta offset) next j =
    comma_fixed_iter f j
      (comma_chart_value p (Comma_Entry f delta offset))"
| "comma_chart_fragment_point p (Comma_Near f delta H) next j =
    (if j = 0 then comma_chart_value p (Comma_Near f delta H)
     else comma_chart_value p next)"

text \<open>This is the selected-value arithmetic used by the production
fragment consumer: complete cycles contribute their displacement and the
remaining phase contributes fewer than ten local edges.  The affine
encoding of Python's prefix arrays is a separate executable-refinement
obligation; this equation concerns the admitted chart semantics.\<close>

fun comma_chart_fragment_closed ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_position
    \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_chart_fragment_closed p (Comma_Entry f delta offset) next j =
    (let L = comma_cycle_length f;
         P = comma_finite_period f (offset mod 10)
     in comma_chart_value p (Comma_Entry f delta offset) +
       (j div L) * P +
       comma_period_displacement f (offset mod 10) (j mod L))"
| "comma_chart_fragment_closed p (Comma_Near f delta H) next j =
    (if j = 0 then comma_chart_value p (Comma_Near f delta H)
     else comma_chart_value p next)"

lemma comma_admitted_entry_fragment_closed:
  fixes f p delta offset j :: nat
  assumes f: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p"
    and offset: "offset \<le> 98"
    and in_block: "j \<le> ((10 ^ (p + delta) - offset -
      comma_finite_headroom f (p mod 924) delta offset) div
      comma_finite_period f (offset mod 10)) * comma_cycle_length f"
  shows "comma_chart_fragment_point p (Comma_Entry f delta offset)
      next j =
    comma_chart_fragment_closed p (Comma_Entry f delta offset)
      next j"
    "j mod comma_cycle_length f < 10"
  using comma_admitted_entry_partial_selection(2,6)
    [OF f exponent offset in_block]
  by (simp_all add: Let_def)

definition comma_chart_step_refined ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow>
    comma_finite_position \<Rightarrow> comma_chart_weight \<Rightarrow> bool" where
  "comma_chart_step_refined p source next weight \<longleftrightarrow>
    (let W = comma_chart_weight_value p weight in
      comma_chart_fragment_point p source next 0 =
        comma_chart_value p source \<and>
      comma_chart_fragment_point p source next W =
        comma_chart_value p next \<and>
      (\<forall>j\<le>W. comma_literal_path j (comma_chart_value p source)
        (comma_chart_fragment_point p source next j)))"

lemma comma_admitted_entry_step_refined:
  fixes f p delta offset h :: nat
  assumes f: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p"
    and offset: "offset \<le> 98"
  defines "h \<equiv> comma_finite_headroom f (p mod 924) delta offset"
  shows "comma_chart_step_refined p (Comma_Entry f delta offset)
    (Comma_Near f delta h)
    (Comma_Chart_Weight (comma_cycle_length f) delta
      (- int (comma_cycle_length f * (offset + h)))
      (comma_finite_period f (offset mod 10)))"
proof -
  let ?P = "comma_finite_period f (offset mod 10)"
  let ?H = "10 ^ (p + delta) - offset"
  let ?L = "comma_cycle_length f"
  let ?c = "(?H - h) div ?P"
  let ?weight = "Comma_Chart_Weight ?L delta
      (- int (?L * (offset + h))) ?P"
  have emission: "comma_chart_weight_value p ?weight = ?c * ?L"
    using comma_entry_chart_exact_literal_path(2,7)
      [OF f exponent offset]
    by (simp add: h_def comma_finite_next_weight_def)
  have endpoint: "comma_fixed_iter f (?c * ?L)
      (comma_chart_value p (Comma_Entry f delta offset)) =
      comma_chart_value p (Comma_Near f delta h)"
  proof -
    have input_bound: "?c * ?L \<le> ((10 ^ (p + delta) - offset -
        comma_finite_headroom f (p mod 924) delta offset) div
        comma_finite_period f (offset mod 10)) * comma_cycle_length f"
      by (simp add: h_def)
    have arithmetic: "comma_fixed_iter f (?c * ?L)
        (comma_chart_value p (Comma_Entry f delta offset)) =
        comma_chart_value p (Comma_Entry f delta offset) + ?c * ?P"
      using comma_admitted_entry_partial_selection(6)
        [OF f exponent offset input_bound]
        comma_cycle_length_admitted[OF f]
      by (simp add: h_def comma_period_displacement_def)
    show ?thesis
      using arithmetic comma_entry_chart_exact_literal_path(3)
        [OF f exponent offset]
      by (simp add: h_def)
  qed
  have partial: "\<forall>j\<le>?c * ?L.
      comma_literal_path j
        (comma_chart_value p (Comma_Entry f delta offset))
        (comma_fixed_iter f j
          (comma_chart_value p (Comma_Entry f delta offset)))"
  proof -
    have edges: "\<forall>j<?c * ?L.
        comma_child
          (comma_fixed_iter f j
            (comma_chart_value p (Comma_Entry f delta offset)))
          (comma_fixed_iter f (Suc j)
            (comma_chart_value p (Comma_Entry f delta offset)))"
      using comma_entry_chart_exact_literal_path(5)
        [OF f exponent offset]
      by (simp add: h_def)
    show ?thesis using comma_fixed_iter_literal_path[OF edges]
      by blast
  qed
  show ?thesis using emission endpoint partial
    by (auto simp: comma_chart_step_refined_def Let_def
      intro: comma_literal_path.zero)
qed

lemma comma_admitted_near_step_refined:
  fixes f p delta H :: nat
  assumes f: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p"
    and headroom: "1 \<le> H" "H \<le> 540"
    and step: "comma_weighted_step (p mod 924)
      (Comma_Near f delta H) = Comma_WNext next weight"
  shows "comma_chart_step_refined p (Comma_Near f delta H)
    next weight"
proof -
  have finite: "comma_finite_step (p mod 924)
      (Comma_Near f delta H) = Comma_Next next"
    using step by (simp add: comma_finite_step_def)
  have unit: "comma_chart_weight_value p weight = 1"
    using comma_near_chart_next_literal(2)
      [OF f exponent headroom finite]
      step by (simp add: comma_finite_next_weight_def)
  have edge: "comma_literal_path 1
      (comma_chart_value p (Comma_Near f delta H))
      (comma_chart_value p next)"
    using comma_near_chart_next_literal(1)
      [OF f exponent headroom finite] by simp
  have partial: "\<forall>j\<le>1. comma_literal_path j
      (comma_chart_value p (Comma_Near f delta H))
      (comma_chart_fragment_point p (Comma_Near f delta H) next j)"
  proof (intro allI impI)
    fix j :: nat assume bound: "j \<le> 1"
    show "comma_literal_path j
        (comma_chart_value p (Comma_Near f delta H))
        (comma_chart_fragment_point p (Comma_Near f delta H) next j)"
    proof (cases "j = 0")
      case True
      then show ?thesis by (simp add: comma_literal_path.zero)
    next
      case False
      then have one: "j = 1" using bound by arith
      show ?thesis using edge by (simp add: one)
    qed
  qed
  show ?thesis using unit partial
    by (simp add: comma_chart_step_refined_def Let_def)
qed

lemma comma_admitted_weighted_step_refined:
  assumes exponent: "5 \<le> p"
    and step: "comma_weighted_step (p mod 924) source =
      Comma_WNext next weight"
  shows "comma_chart_step_refined p source next weight"
proof (cases source)
  case (Comma_Entry f delta offset)
  have valid: "1 \<le> f" "f \<le> 9" "offset \<le> 98"
    using step by (auto simp: Comma_Entry comma_weighted_step_def
      Let_def split: if_splits)
  let ?h = "comma_finite_headroom f (p mod 924) delta offset"
  let ?L = "comma_cycle_length f"
  let ?P = "comma_finite_period f (offset mod 10)"
  have shape: "next = Comma_Near f delta ?h"
    "weight = Comma_Chart_Weight ?L delta
      (- int (?L * (offset + ?h))) ?P"
    using step valid
    by (auto simp: Comma_Entry comma_weighted_step_def Let_def
      split: if_splits)
  show ?thesis
    using comma_admitted_entry_step_refined
      [OF valid(1,2) exponent valid(3)]
      shape by (simp add: Comma_Entry)
next
  case (Comma_Near f delta H)
  have finite: "comma_finite_step (p mod 924)
      (Comma_Near f delta H) = Comma_Next next"
    using step by (simp add: Comma_Near comma_finite_step_def)
  have valid: "1 \<le> f" "f \<le> 9" "1 \<le> H" "H \<le> 540"
    using comma_near_success_admissible[of "p mod 924" f delta H]
      finite by auto
  show ?thesis
    using comma_admitted_near_step_refined
      [OF valid(1,2) exponent valid(3,4)] step
    by (simp add: Comma_Near)
qed


lemma comma_source_chart_step_unique:
  assumes exponent: "5 \<le> p"
    and step: "comma_weighted_step (p mod 924) source =
      Comma_WNext next weight"
    and index: "j < comma_chart_weight_value p weight"
  shows "comma_child (comma_chart_fragment_point p source next j) v
    \<longleftrightarrow>
    v = comma_chart_fragment_point p source next (Suc j)"
proof (cases source)
  case (Comma_Entry f delta offset)
  have valid: "1 \<le> f" "f \<le> 9" "offset \<le> 98"
    using step by (auto simp: Comma_Entry comma_weighted_step_def
      Let_def split: if_splits)
  let ?h = "comma_finite_headroom f (p mod 924) delta offset"
  let ?P = "comma_finite_period f (offset mod 10)"
  let ?L = "comma_cycle_length f"
  let ?c = "(10 ^ (p + delta) - offset - ?h) div ?P"
  have chart_step: "comma_weighted_step (p mod 924)
      (Comma_Entry f delta offset) = Comma_WNext next weight"
    using step by (simp only: Comma_Entry)
  have emitted: "comma_finite_next_weight p (Comma_Entry f delta offset) =
      comma_chart_weight_value p weight"
    by (simp only: comma_finite_next_weight_def chart_step comma_weighted_move.case)
  have period_weight: "comma_finite_next_weight p
      (Comma_Entry f delta offset) = ?c * ?L"
    using comma_entry_chart_exact_literal_path(2)
      [where delta=delta, OF valid(1,2) exponent valid(3)] .
  have amount: "comma_chart_weight_value p weight = ?c * ?L"
    using emitted[symmetric] period_weight by (rule trans)
  show ?thesis
    using comma_entry_chart_exact_literal_path(5)
      [where delta=delta, OF valid(1,2) exponent valid(3)] index amount
    by (auto simp: Comma_Entry)
next
  case (Comma_Near f delta H)
  have chart_step: "comma_weighted_step (p mod 924)
      (Comma_Near f delta H) = Comma_WNext next weight"
    using step by (simp only: Comma_Near)
  have finite: "comma_finite_step (p mod 924)
      (Comma_Near f delta H) = Comma_Next next"
    by (simp only: comma_finite_step_def chart_step comma_erase_weight.simps)
  have valid: "1 \<le> f" "f \<le> 9" "1 \<le> H" "H \<le> 540"
    using comma_near_success_admissible[of "p mod 924" f delta H]
      finite by auto
  have sector: "comma_sector f (p + delta)
      (comma_chart_value p (Comma_Near f delta H))"
    using comma_near_chart_checked_sector[OF valid(1,2) exponent valid(3,4)] .
  have large: "2 \<le> p + delta" using exponent by simp
  have children: "comma_child (comma_chart_value p (Comma_Near f delta H)) v
      \<longleftrightarrow> v = comma_chart_value p next"
    using comma_large_children_complete[OF sector large, of v]
      comma_near_chart_next_literal(3)
        [OF valid(1,2) exponent valid(3,4) finite] by simp
  have emitted: "comma_finite_next_weight p (Comma_Near f delta H) =
      comma_chart_weight_value p weight"
    by (simp only: comma_finite_next_weight_def chart_step comma_weighted_move.case)
  have unit: "comma_finite_next_weight p (Comma_Near f delta H) = 1"
    using comma_near_chart_next_literal(2)
      [OF valid(1,2) exponent valid(3,4) finite] .
  have amount: "comma_chart_weight_value p weight = 1"
    using emitted[symmetric] unit by (rule trans)
  have zero: "j = 0" using index amount by simp
  show ?thesis using children by (simp add: Comma_Near zero)
qed

lemma comma_source_chart_unique_path:
  assumes exponent: "5 \<le> p"
    and step: "comma_weighted_step (p mod 924) source =
      Comma_WNext next weight"
  shows "comma_unique_literal_path (comma_chart_weight_value p weight)
    (comma_chart_value p source) (comma_chart_value p next)"
proof -
  have points: "comma_unique_literal_path (comma_chart_weight_value p weight)
      (comma_chart_fragment_point p source next 0)
      (comma_chart_fragment_point p source next (comma_chart_weight_value p weight))"
    by (rule comma_unique_literal_path_from_points;
        rule comma_source_chart_step_unique[OF exponent step]; assumption)
  have refined: "comma_chart_step_refined p source next weight"
    using comma_admitted_weighted_step_refined[OF exponent step] .
  show ?thesis using points refined
    by (simp add: comma_chart_step_refined_def Let_def)
qed


ML \<open>
  val _ = if null (Thm_Deps.all_oracles
    @{thms comma_admitted_entry_partial_selection
      comma_admitted_weighted_step_refined comma_source_chart_step_unique
      comma_source_chart_unique_path})
    then () else error "Comma chart fragment depends on an oracle";
\<close>

end
