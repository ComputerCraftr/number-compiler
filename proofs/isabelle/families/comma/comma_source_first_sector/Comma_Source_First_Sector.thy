theory Comma_Source_First_Sector
  imports Comma_Closed_Near.Comma_Closed_Near
begin

text \<open>The first sector combines a closed Entry clock and a strict Near
prefix with the next chart event. The receipt stops before its decisive edge.\<close>

lemma comma_near_prefix_endpoint_reserve:
  fixes n f h t :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and initial: "1 \<le> h" "h \<le> 540"
    and positive: "0 < n"
    and path: "comma_near_prefix n f h t"
  shows "(if f < 9 then 2 else 1) \<le> t"
  using path sector initial positive
proof (induction n arbitrary: h)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have h_bounds: "1 \<le> h" "h \<le> 540" using Suc.prems by auto
  obtain j where step:
      "comma_finite_step 0 (Comma_Near f 0 h) =
        Comma_Next (Comma_Near f 0 j)"
    and tail: "comma_near_prefix n f j t"
    using Suc.prems by auto
  let ?d = "(10 - h mod 10) mod 10"
  have step_formula:
      "10 * ?d + f + (if f < 9 then 1 else 0) < h"
      "j = h - (10 * ?d + f)"
    using step sector h_bounds
    by (auto simp: comma_near_internal_iff
      [OF sector(1) sector(2) h_bounds(1) h_bounds(2)])
  have margin: "(if f < 9 then 1 else 0) < j"
    using step_formula by (simp only: less_diff_conv add.commute)
  have j_reserve: "(if f < 9 then 2 else 1) \<le> j"
    using margin by (cases "f < 9") simp_all
  have j_bounds: "1 \<le> j" "j \<le> 540"
  proof -
    show "1 \<le> j" using j_reserve by (cases "f < 9") simp_all
    have "j \<le> h" using step_formula(2) by simp
    then show "j \<le> 540" by (rule order_trans[OF _ h_bounds(2)])
  qed
  show ?case
  proof (cases "n = 0")
    case True
    then have "t = j" using tail by simp
    then show ?thesis using j_reserve by simp
  next
    case False
    have tail_positive: "0 < n" using False by simp
    have tail_reserve:
      "(if f < 9 then 2 else 1) \<le> t"
      by (rule Suc.IH[OF tail sector j_bounds tail_positive])
    show ?thesis by (rule tail_reserve)
  qed
qed

definition comma_source_first_sector ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    nat \<times> nat \<times> comma_finite_move" where
  "comma_source_first_sector f p delta offset =
    (let h = comma_finite_headroom f (p mod 924) delta offset;
         P = comma_finite_period f (offset mod 10);
         L = comma_cycle_length f;
         steps = ((10 ^ (p + delta) - offset - h) div P) * L;
         (n,t) = comma_near_closed_germ f h
     in (steps + n,t,comma_finite_step (p mod 924) (Comma_Near f delta t)))"

theorem comma_source_first_sector_source:
  fixes f p delta offset elapsed t h steps n :: nat
    and event :: comma_finite_move
  assumes sector: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p"
    and offset: "offset \<le> 98"
    and packet: "comma_source_first_sector f p delta offset = (elapsed,t,event)"
  defines "h \<equiv> comma_finite_headroom f (p mod 924) delta offset"
    and "steps \<equiv> ((10 ^ (p + delta) - offset - h) div
      comma_finite_period f (offset mod 10)) * comma_cycle_length f"
    and "n \<equiv> fst (comma_near_closed_germ f h)"
  shows "elapsed = steps + n"
    and "comma_literal_path elapsed (comma_chart_value p (Comma_Entry f delta offset))
      (comma_chart_value p (Comma_Near f delta t))"
    and "comma_near_prefix n f h t"
    and "1 \<le> t" "t \<le> 540"
    and "comma_near_decisive f t"
    and "event = comma_finite_step (p mod 924) (Comma_Near f delta t)"
proof -
  have h_bounds: "1 \<le> h" "h \<le> 540"
    using comma_finite_entry_headroom_admitted[OF sector exponent offset, of delta]
    by (simp_all add: h_def)
  obtain k u where closed: "comma_near_closed_germ f h = (k,u)"
    by (cases "comma_near_closed_germ f h") auto
  have germ: "comma_near_germ f h = (k,u)"
    using comma_near_closed_germ_correct[OF sector h_bounds] closed by simp
  have checked: "comma_source_first_sector f p delta offset =
      (steps + k,u,comma_finite_step (p mod 924) (Comma_Near f delta u))"
    by (simp only: comma_source_first_sector_def Let_def h_def[symmetric]
      steps_def[symmetric] closed prod.case)
  have fields: "n = k" "t = u" "elapsed = steps + k"
    "event = comma_finite_step (p mod 924) (Comma_Near f delta u)"
    using packet checked closed by (auto simp: n_def)
  have prefix: "comma_near_prefix k f h u" and decisive: "comma_near_decisive f u"
    using comma_near_germ_refines[OF germ] by blast+
  have displacement: "h = u + comma_period_displacement f
      ((10 - h mod 10) mod 10) k"
    by (rule comma_near_prefix_displacement_refines[OF sector h_bounds refl prefix])
  have upper: "u \<le> 540" using h_bounds displacement by arith
  have lower: "1 \<le> u"
  proof (cases "k=0")
    case True
    then show ?thesis using prefix h_bounds by simp
  next
    case False
    have "0 < k" using False by simp
    then have "(if f < 9 then 2 else 1) \<le> u"
      by (rule comma_near_prefix_endpoint_reserve[OF sector h_bounds _ prefix])
    then show ?thesis by (cases "f < 9") simp_all
  qed
  show "elapsed = steps + n" using fields by simp
  show "comma_literal_path elapsed (comma_chart_value p (Comma_Entry f delta offset))
      (comma_chart_value p (Comma_Near f delta t))"
  proof -
    have entry: "comma_literal_path steps (comma_chart_value p (Comma_Entry f delta offset))
        (comma_chart_value p (Comma_Near f delta h))"
      using comma_entry_chart_exact_literal_path(4)[OF sector exponent offset, of delta]
      by (simp add: h_def steps_def diff_diff_left)
    have near: "comma_literal_path k (comma_chart_value p (Comma_Near f delta h))
        (comma_chart_value p (Comma_Near f delta u))"
      by (rule comma_near_prefix_literal[OF sector exponent h_bounds prefix])
    show ?thesis using comma_literal_path_append[OF entry near] fields by simp
  qed
  show "comma_near_prefix n f h t" using prefix fields by simp
  show "1 \<le> t" "t \<le> 540" using lower upper fields by simp_all
  show "comma_near_decisive f t" using decisive fields by simp
  show "event = comma_finite_step (p mod 924) (Comma_Near f delta t)" using fields by simp
qed

theorem comma_source_first_sector_next:
  assumes sector: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p" and offset: "offset \<le> 98"
    and packet: "comma_source_first_sector f p delta offset =
      (elapsed,t,Comma_Next target)"
  shows "comma_literal_path (Suc elapsed)
      (comma_chart_value p (Comma_Entry f delta offset)) (comma_chart_value p target)"
    and "comma_large_children f (p + delta)
      (comma_chart_value p (Comma_Near f delta t)) = [comma_chart_value p target]"
proof -
  have prefix: "comma_literal_path elapsed
      (comma_chart_value p (Comma_Entry f delta offset))
      (comma_chart_value p (Comma_Near f delta t))"
    and t: "1 \<le> t" "t \<le> 540"
    and outcome: "Comma_Next target =
      comma_finite_step (p mod 924) (Comma_Near f delta t)"
    using comma_source_first_sector_source[OF sector exponent offset packet] by blast+
  have step: "comma_finite_step (p mod 924) (Comma_Near f delta t) = Comma_Next target"
    using outcome by simp
  note result = comma_near_chart_next_literal[OF sector exponent t step]
  show "comma_literal_path (Suc elapsed)
      (comma_chart_value p (Comma_Entry f delta offset)) (comma_chart_value p target)"
    using comma_literal_path_append[OF prefix result(1)] by simp
  show "comma_large_children f (p + delta)
      (comma_chart_value p (Comma_Near f delta t)) = [comma_chart_value p target]"
    using result(3) .
qed

theorem comma_source_first_sector_fork:
  assumes sector: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p" and offset: "offset \<le> 98"
    and packet: "comma_source_first_sector f p delta offset =
      (elapsed,t,Comma_Fork a delta)"
  shows "a = f + 1" "f < 9"
    "comma_large_children f (p + delta) (comma_chart_value p (Comma_Near f delta t)) =
      [comma_near_boundary a (p + delta), comma_zero_boundary a (p + delta)]"
proof -
  have t: "1 \<le> t" "t \<le> 540"
    and event: "Comma_Fork a delta =
      comma_finite_step (p mod 924) (Comma_Near f delta t)"
    using comma_source_first_sector_source[OF sector exponent offset packet] by blast+
  have source: "comma_sector f (p + delta) (comma_chart_value p (Comma_Near f delta t))"
    by (rule comma_near_chart_checked_sector[OF sector exponent t])
  have step: "comma_finite_step (p mod 924) (Comma_Near f delta t) = Comma_Fork a delta"
    using event by simp
  show "a = f + 1" "f < 9"
    "comma_large_children f (p + delta) (comma_chart_value p (Comma_Near f delta t)) =
      [comma_near_boundary a (p + delta), comma_zero_boundary a (p + delta)]"
    using comma_near_chart_fork[OF source _ refl refl step] exponent by auto
qed

theorem comma_source_first_sector_landmine:
  assumes sector: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p" and offset: "offset \<le> 98"
    and packet: "comma_source_first_sector f p delta offset =
      (elapsed,t,Comma_Landmine delta)"
  shows "comma_large_children f (p + delta) (comma_chart_value p (Comma_Near f delta t)) = []"
    and "\<nexists>target. comma_child (comma_chart_value p (Comma_Near f delta t)) target"
proof -
  have t: "1 \<le> t" "t \<le> 540"
    and event: "Comma_Landmine delta =
      comma_finite_step (p mod 924) (Comma_Near f delta t)"
    using comma_source_first_sector_source[OF sector exponent offset packet] by blast+
  have source: "comma_sector f (p + delta) (comma_chart_value p (Comma_Near f delta t))"
    by (rule comma_near_chart_checked_sector[OF sector exponent t])
  have step: "comma_finite_step (p mod 924) (Comma_Near f delta t) = Comma_Landmine delta"
    using event by simp
  show "comma_large_children f (p + delta) (comma_chart_value p (Comma_Near f delta t)) = []"
    "\<nexists>target. comma_child (comma_chart_value p (Comma_Near f delta t)) target"
    using comma_near_chart_landmine[OF source _ refl refl step] exponent by auto
qed

ML \<open>
  val checked = @{thms comma_near_prefix_endpoint_reserve
    comma_source_first_sector_source comma_source_first_sector_next
    comma_source_first_sector_fork comma_source_first_sector_landmine};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in source sector";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped source sector proof" else ();
\<close>

end
