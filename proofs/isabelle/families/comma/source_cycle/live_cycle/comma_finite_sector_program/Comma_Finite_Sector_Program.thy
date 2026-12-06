theory Comma_Finite_Sector_Program
  imports Comma_Source_Sector_Formula.Comma_Source_Sector_Formula
begin

text \<open>A finite sector program contains only certified arithmetic
parameters and bounded displacement tables. It is interpreted at an
absolute exponent and literal cut, which are not part of the key.\<close>

datatype comma_finite_sector_program =
    Comma_Entry_Program nat nat nat nat "nat list" "nat list"
  | Comma_Near_Program nat "nat list"

fun comma_finite_program_duration :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_sector_program \<Rightarrow> nat" where
  "comma_finite_program_duration p (Comma_Entry f delta offset) (Comma_Entry_Program h period width germ entry near) =
    ((10^(p+delta)-offset-h) div period)*width + germ"
| "comma_finite_program_duration p (Comma_Near f delta h) (Comma_Near_Program germ near) = germ"
| "comma_finite_program_duration p source program = 0"

fun comma_finite_program_point :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_sector_program \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_finite_program_point p (Comma_Entry f delta offset) (Comma_Entry_Program h period width germ entry near) j =
    (let span = ((10^(p+delta)-offset-h) div period)*width in
      if j \<le> span then f*10^(p+delta)+offset+(j div width)*period+entry!(j mod width)
      else (f+1)*10^(p+delta)-(h-near!(j-span)))"
| "comma_finite_program_point p (Comma_Near f delta h) (Comma_Near_Program germ near) j =
    (f+1)*10^(p+delta)-(h-near!j)"
| "comma_finite_program_point p source program j = 0"

definition comma_entry_program_checked ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> bool" where
  "comma_entry_program_checked phase f delta offset h period width germ entry near \<longleftrightarrow>
    phase < 924 \<and> 1 \<le> f \<and> f \<le> 9 \<and> offset \<le> 98 \<and>
    comma_finite_headroom f phase delta offset = h \<and>
    comma_finite_period f (offset mod 10) = period \<and>
    comma_cycle_length f = width \<and> 0 < width \<and> 0 < period \<and>
    fst (comma_near_closed_germ f h) = germ \<and>
    List.length entry = width \<and> List.length near = Suc germ \<and>
    (\<forall>i<width. comma_period_displacement f (offset mod 10) i = entry!i) \<and>
    (\<forall>i\<le>germ. comma_period_displacement f ((10-h mod 10) mod 10) i = near!i)"

definition comma_near_program_checked ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> bool" where
  "comma_near_program_checked f h germ near \<longleftrightarrow>
    1 \<le> f \<and> f \<le> 9 \<and> 1 \<le> h \<and> h \<le> 540 \<and>
    fst (comma_near_closed_germ f h) = germ \<and> List.length near = Suc germ \<and>
    (\<forall>i\<le>germ. comma_period_displacement f ((10-h mod 10) mod 10) i = near!i)"

text \<open>An Entry program's table shape is reusable across exponents when
the chart and its one local power residue agree. The exponent guard remains
separate: the residue projection is only exact from exponent 5 onward. The
program payload is shared, while each occurrence keeps its own phase check
and its own exponent-indexed numeric interpretation. This guard cannot be
lowered to 4: for leading digit 3 and entering digit 0, the local modulus is
480, while at exponent 4 the exact power residue is 400 and the eventual
projected clock gives 160.\<close>

lemma comma_finite_headroom_same_power_residue:
  fixes f p q delta offset :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and p_exponent: "5 \<le> p" and q_exponent: "5 \<le> q"
    and offset: "offset \<le> 98"
    and p_power:
      "10 ^ (p + delta) mod comma_finite_period f (offset mod 10) =
       residue"
    and q_power:
      "10 ^ (q + delta) mod comma_finite_period f (offset mod 10) =
       residue"
  shows "comma_finite_headroom f (p mod 924) delta offset =
    comma_finite_headroom f (q mod 924) delta offset"
proof -
  have p_refines:
      "comma_finite_headroom f (p mod 924) delta offset =
       1 + comma_finite_guard_extra f +
         nat ((int (10 ^ (p + delta) mod comma_finite_period f (offset mod 10)) -
           int offset - int (1 + comma_finite_guard_extra f)) mod
             int (comma_finite_period f (offset mod 10)))"
    using comma_finite_headroom_refines[OF sector p_exponent, of delta offset]
    by simp
  have q_refines:
      "comma_finite_headroom f (q mod 924) delta offset =
       1 + comma_finite_guard_extra f +
         nat ((int (10 ^ (q + delta) mod comma_finite_period f (offset mod 10)) -
           int offset - int (1 + comma_finite_guard_extra f)) mod
             int (comma_finite_period f (offset mod 10)))"
    using comma_finite_headroom_refines[OF sector q_exponent, of delta offset]
    by simp
  show ?thesis using p_refines q_refines p_power q_power by simp
qed

lemma comma_entry_sector_power_action_rebase:
  fixes f p q delta offset :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and p_exponent: "5 \<le> p" and q_exponent: "5 \<le> q"
    and offset: "offset \<le> 98"
    and p_power:
      "10 ^ (p + delta) mod comma_finite_period f (offset mod 10) =
       residue"
    and q_power:
      "10 ^ (q + delta) mod comma_finite_period f (offset mod 10) =
       residue"
  shows "comma_weighted_step (p mod 924) (Comma_Entry f delta offset) =
      comma_weighted_step (q mod 924) (Comma_Entry f delta offset)"
    "fst (snd (comma_source_first_sector f p delta offset)) =
      fst (snd (comma_source_first_sector f q delta offset))"
    "snd (snd (comma_source_first_sector f p delta offset)) =
      snd (snd (comma_source_first_sector f q delta offset))"
    "comma_round_crossing
       (Comma_Near f delta (fst (snd (comma_source_first_sector f p delta offset)))) successor =
     comma_round_crossing
       (Comma_Near f delta (fst (snd (comma_source_first_sector f q delta offset)))) successor"
proof -
  have headroom:
    "comma_finite_headroom f (p mod 924) delta offset =
     comma_finite_headroom f (q mod 924) delta offset"
    by (rule comma_finite_headroom_same_power_residue[OF sector p_exponent q_exponent offset p_power q_power])
  show "comma_weighted_step (p mod 924) (Comma_Entry f delta offset) =
      comma_weighted_step (q mod 924) (Comma_Entry f delta offset)"
    using headroom by (simp add: comma_weighted_step_def Let_def)
  show "fst (snd (comma_source_first_sector f p delta offset)) =
      fst (snd (comma_source_first_sector f q delta offset))"
    using headroom by (simp add: comma_source_first_sector_def Let_def split: prod.splits)
  show "snd (snd (comma_source_first_sector f p delta offset)) =
      snd (snd (comma_source_first_sector f q delta offset))"
    using headroom by (simp add: comma_source_first_sector_def Let_def
      comma_finite_step_def comma_weighted_step_def split: prod.splits)
  show "comma_round_crossing
       (Comma_Near f delta (fst (snd (comma_source_first_sector f p delta offset)))) successor =
     comma_round_crossing
       (Comma_Near f delta (fst (snd (comma_source_first_sector f q delta offset)))) successor"
    using headroom by (simp add: comma_source_first_sector_def Let_def split: prod.splits)
qed

text \<open>The exact source selector evaluates the reusable Entry weight at the
source exponent, then adds the duration of the bounded Near germ.\<close>

lemma comma_entry_source_first_hit_weighted:
  fixes f p delta offset :: nat
  assumes sector: "1 \<le> f" "f \<le> 9"
    and exponent: "5 \<le> p"
    and offset: "offset \<le> 98"
  defines "h \<equiv> comma_finite_headroom f (p mod 924) delta offset"
    and "period \<equiv> comma_finite_period f (offset mod 10)"
    and "width \<equiv> comma_cycle_length f"
  shows "fst (comma_source_first_sector f p delta offset) =
      comma_chart_weight_value p
        (Comma_Chart_Weight width delta (- int (width * (offset + h))) period) +
        fst (comma_near_closed_germ f h)"
proof -
  let ?weight = "Comma_Chart_Weight width delta (- int (width * (offset + h))) period"
  have entry_weight:
      "comma_finite_next_weight p (Comma_Entry f delta offset) =
       (((10 ^ (p + delta) - offset - h) div period) * width)"
    using comma_entry_chart_exact_literal_path(2)
      [OF sector exponent offset, of delta]
    by (simp add: h_def period_def width_def)
  have weighted_action:
      "comma_weighted_step (p mod 924) (Comma_Entry f delta offset) =
       Comma_WNext (Comma_Near f delta h) ?weight"
    using comma_entry_chart_exact_literal_path(7)
      [OF sector exponent offset, of delta]
    by (simp add: h_def period_def width_def)
  have action_value:
      "comma_chart_weight_value p ?weight =
       comma_finite_next_weight p (Comma_Entry f delta offset)"
    using weighted_action by (simp add: comma_finite_next_weight_def)
  show ?thesis
    using entry_weight action_value
    by (simp add: comma_source_first_sector_def h_def period_def width_def
      Let_def split: prod.splits)
qed

lemma comma_entry_program_checked_power_rebase:
  assumes checked:
      "comma_entry_program_checked phase f delta offset h period width germ entry near"
    and p_exponent: "5 \<le> p" and q_exponent: "5 \<le> q"
    and p_phase: "phase = p mod 924"
    and q_phase: "phase' = q mod 924"
    and p_power: "10 ^ (p + delta) mod period = residue"
    and q_power: "10 ^ (q + delta) mod period = residue"
  shows "comma_entry_program_checked phase' f delta offset h period width germ entry near"
proof -
  have sector: "1 \<le> f" "f \<le> 9"
    and bound: "offset \<le> 98"
    and period: "period = comma_finite_period f (offset mod 10)"
    and headroom: "comma_finite_headroom f phase delta offset = h"
    using checked by (auto simp: comma_entry_program_checked_def)
  have source_power:
      "10 ^ (p + delta) mod comma_finite_period f (offset mod 10) =
       residue"
    using p_power period by simp
  have target_power:
      "10 ^ (q + delta) mod comma_finite_period f (offset mod 10) =
       residue"
    using q_power period by simp
  have rebased:
      "comma_finite_headroom f (p mod 924) delta offset =
       comma_finite_headroom f (q mod 924) delta offset"
    by (rule comma_finite_headroom_same_power_residue[OF sector p_exponent q_exponent bound source_power target_power])
  have q_headroom: "comma_finite_headroom f phase' delta offset = h"
    using headroom rebased p_phase q_phase by simp
  show ?thesis
    using checked q_phase q_headroom
    by (auto simp: comma_entry_program_checked_def)
qed

lemma comma_entry_program_checked_phase_residue_rebase:
  assumes checked:
      "comma_entry_program_checked phase f delta offset h period width germ entry near"
    and phase_bound: "phase < 924" and phase'_bound: "phase' < 924"
    and phase_power:
      "comma_power_residue_fast period ((phase + delta) mod 924) = residue"
    and phase'_power:
      "comma_power_residue_fast period ((phase' + delta) mod 924) = residue"
  shows "comma_entry_program_checked phase' f delta offset h period width germ entry near"
proof -
  have sector: "1 \<le> f" "f \<le> 9"
    and bound: "offset \<le> 98"
    and period: "period = comma_finite_period f (offset mod 10)"
    and headroom: "comma_finite_headroom f phase delta offset = h"
    using checked by (auto simp: comma_entry_program_checked_def)
  have f_admitted: "f \<in> {1..<10}" using sector by auto
  have digit_admitted: "offset mod 10 \<in> {0..<10}" by simp
  have catalog_source:
      "comma_finite_period f (offset mod 10) \<in> comma_cycle_displacements"
    using comma_finite_period_in_catalog f_admitted digit_admitted by blast
  have catalog: "period \<in> comma_cycle_displacements"
    using catalog_source period by simp
  have phase_power_exact:
      "comma_power_residue period ((phase + delta) mod 924) = residue"
    using comma_power_residue_fast_correct[OF catalog, of "(phase + delta) mod 924"]
      phase_power by simp
  have phase'_power_exact:
      "comma_power_residue period ((phase' + delta) mod 924) = residue"
    using comma_power_residue_fast_correct[OF catalog, of "(phase' + delta) mod 924"]
      phase'_power by simp
  have q_headroom: "comma_finite_headroom f phase' delta offset = h"
    using headroom phase_power_exact phase'_power_exact period
    by (simp add: comma_finite_headroom_def Let_def)
  show ?thesis
    using checked phase'_bound q_headroom
    by (auto simp: comma_entry_program_checked_def)
qed

theorem comma_entry_program_exact:
  assumes checked: "comma_entry_program_checked phase f delta offset h period width germ entry near"
    and exponent: "5 \<le> p" and phase: "p mod 924 = phase"
  defines "program \<equiv> Comma_Entry_Program h period width germ entry near"
    and "source \<equiv> Comma_Entry f delta offset"
  shows "comma_finite_program_duration p source program = comma_symbolic_sector_duration p source"
    "j \<le> comma_finite_program_duration p source program \<Longrightarrow>
      comma_finite_program_point p source program j = comma_symbolic_sector_point p source j"
proof -
  have data: "comma_finite_headroom f phase delta offset = h"
    "comma_finite_period f (offset mod 10) = period" "comma_cycle_length f = width"
    "0 < width" "fst (comma_near_closed_germ f h) = germ"
    "\<And>i. i<width \<Longrightarrow> comma_period_displacement f (offset mod 10) i = entry!i"
    "\<And>i. i\<le>germ \<Longrightarrow> comma_period_displacement f ((10-h mod 10) mod 10) i = near!i"
    using checked by (auto simp: comma_entry_program_checked_def)
  show duration: "comma_finite_program_duration p source program = comma_symbolic_sector_duration p source"
    using data phase by (simp add: source_def program_def comma_descriptor_sector_formulas_exact[symmetric] Let_def)
  assume bound: "j \<le> comma_finite_program_duration p source program"
  let ?span = "((10^(p+delta)-offset-h) div period)*width"
  have entry: "comma_period_displacement f (offset mod 10) (j mod width) = entry!(j mod width)"
    by (rule data(6)) (use data(4) in simp)
  have near: "comma_period_displacement f ((10-h mod 10) mod 10) (j-?span) = near!(j-?span)"
    if "\<not> j \<le> ?span"
    by (rule data(7)) (use bound that in \<open>simp add: source_def program_def Let_def; arith\<close>)
  show "comma_finite_program_point p source program j = comma_symbolic_sector_point p source j"
    using data phase entry near by (auto simp: source_def program_def
      comma_descriptor_sector_formulas_exact[symmetric] Let_def)
qed

theorem comma_entry_program_power_reuse:
  assumes checked:
      "comma_entry_program_checked phase f delta offset h period width germ entry near"
    and p_exponent: "5 \<le> p" and q_exponent: "5 \<le> q"
    and p_phase: "phase = p mod 924"
    and q_phase: "phase' = q mod 924"
    and p_power: "10 ^ (p + delta) mod period = residue"
    and q_power: "10 ^ (q + delta) mod period = residue"
  defines "source \<equiv> Comma_Entry f delta offset"
    and "program \<equiv> Comma_Entry_Program h period width germ entry near"
  shows "comma_entry_program_checked phase' f delta offset h period width germ entry near"
    "comma_finite_program_duration p source program = comma_symbolic_sector_duration p source"
    "j \<le> comma_finite_program_duration p source program \<Longrightarrow>
      comma_finite_program_point p source program j = comma_symbolic_sector_point p source j"
    "comma_finite_program_duration q source program = comma_symbolic_sector_duration q source"
    "j \<le> comma_finite_program_duration q source program \<Longrightarrow>
      comma_finite_program_point q source program j = comma_symbolic_sector_point q source j"
proof -
  have p_phase_exact: "p mod 924 = phase"
    by (rule sym[OF p_phase])
  have q_phase_exact: "q mod 924 = phase'"
    by (rule sym[OF q_phase])
  have q_checked:
    "comma_entry_program_checked phase' f delta offset h period width germ entry near"
    by (rule comma_entry_program_checked_power_rebase[OF checked p_exponent q_exponent
      p_phase q_phase p_power q_power])
  show checked':
    "comma_entry_program_checked phase' f delta offset h period width germ entry near"
    by (rule q_checked)
  show "comma_finite_program_duration p source program = comma_symbolic_sector_duration p source"
    using comma_entry_program_exact(1)[OF checked p_exponent p_phase_exact]
    unfolding source_def program_def by simp
  show "j \<le> comma_finite_program_duration p source program \<Longrightarrow>
      comma_finite_program_point p source program j = comma_symbolic_sector_point p source j"
    using comma_entry_program_exact(2)[OF checked p_exponent p_phase_exact]
    unfolding source_def program_def by simp
  show "comma_finite_program_duration q source program = comma_symbolic_sector_duration q source"
    using comma_entry_program_exact(1)[OF q_checked q_exponent q_phase_exact]
    unfolding source_def program_def by simp
  show "j \<le> comma_finite_program_duration q source program \<Longrightarrow>
      comma_finite_program_point q source program j = comma_symbolic_sector_point q source j"
    using comma_entry_program_exact(2)[OF q_checked q_exponent q_phase_exact]
    unfolding source_def program_def by simp
qed

theorem comma_near_program_exact:
  assumes checked: "comma_near_program_checked f h germ near"
    and cut: "j \<le> comma_finite_program_duration p (Comma_Near f delta h) (Comma_Near_Program germ near)"
  shows "comma_finite_program_duration p (Comma_Near f delta h) (Comma_Near_Program germ near) =
      comma_symbolic_sector_duration p (Comma_Near f delta h)"
    "comma_finite_program_point p (Comma_Near f delta h) (Comma_Near_Program germ near) j =
      comma_symbolic_sector_point p (Comma_Near f delta h) j"
  using checked cut by (auto simp: comma_near_program_checked_def
    comma_descriptor_sector_formulas_exact[symmetric])



definition comma_displacement_table_at :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> bool" where
  "comma_displacement_table_at f digit table i \<longleftrightarrow>
    comma_period_displacement f digit i = table!i"


lemma comma_indexed_displacement_table_bounded:
  assumes "list_all (comma_displacement_table_at f digit table) [0..<n]"
  shows "\<forall>i<n. comma_period_displacement f digit i = table!i"
  using assms by (auto simp: list_all_iff comma_displacement_table_at_def)


lemma comma_displacement_bound_le:
  assumes "\<forall>i<bound. comma_period_displacement f digit i = table!i"
    and "Suc limit = bound"
  shows "\<forall>i\<le>limit. comma_period_displacement f digit i = table!i"
  using assms by auto

ML_file "finite_displacement_issuer.ML"
ML_file "finite_sector_issuer.ML"
ML_file "finite_sector_auto_issuer.ML"


ML \<open>
  val checked = @{thms comma_finite_headroom_same_power_residue
    comma_entry_sector_power_action_rebase comma_entry_source_first_hit_weighted
    comma_entry_program_checked_power_rebase
    comma_entry_program_checked_phase_residue_rebase
    comma_entry_program_exact comma_entry_program_power_reuse comma_near_program_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Finite sector program"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
