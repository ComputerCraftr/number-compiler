theory Comma_Source_Sector_Formula
  imports Comma_Source_Round_Descriptor.Comma_Source_Round_Descriptor
begin

text \<open>These explicit numeric formulas specify the two grouped sector
primitives used by the descriptor. Subtraction is natural (saturating), and
the cut index is a literal elapsed count. Finite headroom, period,
displacement, and closed Near germ remain separately named native primitives.\<close>

fun comma_descriptor_sector_elapsed :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> nat" where
  "comma_descriptor_sector_elapsed p (Comma_Entry f delta offset) =
    (let h = comma_finite_headroom f (p mod 924) delta offset;
         period = comma_finite_period f (offset mod 10);
         length = comma_cycle_length f;
         entry = ((10^(p+delta)-offset-h) div period)*length
     in entry + fst (comma_near_closed_germ f h))"
| "comma_descriptor_sector_elapsed p (Comma_Near f delta h) = fst (comma_near_closed_germ f h)"

fun comma_descriptor_sector_cut :: "nat \<Rightarrow> comma_finite_position \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_descriptor_sector_cut p (Comma_Entry f delta offset) j =
    (let h = comma_finite_headroom f (p mod 924) delta offset;
         period = comma_finite_period f (offset mod 10);
         length = comma_cycle_length f;
         entry = ((10^(p+delta)-offset-h) div period)*length
     in if j \<le> entry then f*10^(p+delta)+offset + (j div length)*period +
         comma_period_displacement f (offset mod 10) (j mod length)
       else (f+1)*10^(p+delta) -
         (h - comma_period_displacement f ((10-h mod 10) mod 10) (j-entry)))"
| "comma_descriptor_sector_cut p (Comma_Near f delta h) j =
    (f+1)*10^(p+delta) - (h - comma_period_displacement f ((10-h mod 10) mod 10) j)"

lemma comma_descriptor_sector_formulas_exact:
  "comma_descriptor_sector_elapsed p source = comma_symbolic_sector_duration p source"
  "comma_descriptor_sector_cut p source j = comma_symbolic_sector_point p source j"
  by (cases source;
      simp add: comma_source_first_sector_def comma_first_sector_writer_point_def
        comma_symbolic_entry_cut_def comma_symbolic_near_cut_def comma_chart_value_def Let_def
        split: prod.splits)+

fun comma_descriptor_formula_duration :: "nat \<Rightarrow> comma_round_descriptor \<Rightarrow> nat" where
  "comma_descriptor_formula_duration p (Comma_Descriptor_Stop source) = comma_descriptor_sector_elapsed p source"
| "comma_descriptor_formula_duration p (Comma_Descriptor_Cross source successor) = Suc (comma_descriptor_sector_elapsed p source)"
| "comma_descriptor_formula_duration p (Comma_Descriptor_Next source successor tail) =
    Suc (comma_descriptor_sector_elapsed p source) + comma_descriptor_formula_duration p tail"

fun comma_descriptor_formula_point :: "nat \<Rightarrow> comma_round_descriptor \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_descriptor_formula_point p (Comma_Descriptor_Stop source) j = comma_descriptor_sector_cut p source j"
| "comma_descriptor_formula_point p (Comma_Descriptor_Cross source successor) j =
    (if j \<le> comma_descriptor_sector_elapsed p source then comma_descriptor_sector_cut p source j
     else comma_chart_value p successor)"
| "comma_descriptor_formula_point p (Comma_Descriptor_Next source successor tail) j =
    (if j \<le> comma_descriptor_sector_elapsed p source then comma_descriptor_sector_cut p source j
     else comma_descriptor_formula_point p tail (j - Suc (comma_descriptor_sector_elapsed p source)))"

lemma comma_descriptor_formula_exact:
  "comma_descriptor_formula_duration p descriptor = comma_descriptor_duration p descriptor"
  "comma_descriptor_formula_point p descriptor j = comma_descriptor_point p descriptor j"
proof -
  show "comma_descriptor_formula_duration p descriptor = comma_descriptor_duration p descriptor"
    by (induction descriptor) (simp_all only: comma_descriptor_formula_duration.simps
      comma_descriptor_duration.simps comma_descriptor_sector_formulas_exact)
  show "comma_descriptor_formula_point p descriptor j = comma_descriptor_point p descriptor j"
    by (induction descriptor arbitrary: j) (simp_all only: comma_descriptor_formula_point.simps
      comma_descriptor_point.simps comma_descriptor_sector_formulas_exact)
qed

theorem comma_source_round_formula_exact:
  assumes "comma_round_admitted source"
  shows "comma_descriptor_formula_duration p (comma_source_round_descriptor p source) =
      fst (comma_symbolic_round_receipt p source)"
    "comma_descriptor_formula_point p (comma_source_round_descriptor p source) j =
      comma_symbolic_round_point p source j"
  using comma_source_round_descriptor_exact[OF assms] by (simp_all add: comma_descriptor_formula_exact)

ML \<open>
  val checked = @{thms comma_descriptor_sector_formulas_exact comma_descriptor_formula_exact
    comma_source_round_formula_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Source descriptor sector formulas"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
