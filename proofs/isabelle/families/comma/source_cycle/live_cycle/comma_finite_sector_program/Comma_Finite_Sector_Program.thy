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
  val checked = @{thms comma_entry_program_exact comma_near_program_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Finite sector program"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
