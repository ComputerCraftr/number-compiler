theory Comma_Descriptor_Program_Fold
  imports Comma_Finite_Sector_Program.Comma_Finite_Sector_Program
begin


fun comma_program_descriptor_sources :: "comma_round_descriptor \<Rightarrow> comma_finite_position list" where
  "comma_program_descriptor_sources (Comma_Descriptor_Stop source) = [source]"
| "comma_program_descriptor_sources (Comma_Descriptor_Cross source successor) = [source]"
| "comma_program_descriptor_sources (Comma_Descriptor_Next source successor tail) =
    source # comma_program_descriptor_sources tail"

fun comma_sector_program_checked ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_finite_sector_program \<Rightarrow> bool" where
  "comma_sector_program_checked phase (Comma_Entry f delta offset) (Comma_Entry_Program h period width germ entry near) =
    comma_entry_program_checked phase f delta offset h period width germ entry near"
| "comma_sector_program_checked phase (Comma_Near f delta h) (Comma_Near_Program germ near) =
    comma_near_program_checked f h germ near"
| "comma_sector_program_checked phase source program = False"

lemma comma_sector_program_checked_admitted:
  assumes checked: "comma_sector_program_checked phase source program"
  shows "comma_round_admitted source"
  using checked
  by (cases source; cases program)
    (auto simp: comma_sector_program_checked.simps
      comma_entry_program_checked_def comma_near_program_checked_def)

text \<open>This is the producer/consumer boundary for phase-free Entry
program reuse. A previously checked source chart and an equal local power
residue issue the same immutable sector program at the new phase; the
result is exactly the per-sector fact consumed by the existing ordered fold.
The absolute exponents remain separate parameters to the exact interpreter.\<close>

lemma comma_entry_program_reuse_fold_input:
  assumes checked:
      "comma_entry_program_checked phase f delta offset h period width germ entry near"
    and phase_bound: "phase < 924" and phase'_bound: "phase' < 924"
    and phase_power:
      "comma_power_residue_fast period ((phase + delta) mod 924) = residue"
    and phase'_power:
      "comma_power_residue_fast period ((phase' + delta) mod 924) = residue"
  shows "comma_sector_program_checked phase' (Comma_Entry f delta offset)
      (Comma_Entry_Program h period width germ entry near)"
proof -
  have rebased:
      "comma_entry_program_checked phase' f delta offset h period width germ entry near"
    by (rule comma_entry_program_checked_phase_residue_rebase
      [OF checked phase_bound phase'_bound phase_power phase'_power])
  show ?thesis using rebased by simp
qed

lemma comma_checked_sector_program_sound:
  assumes checked: "comma_sector_program_checked phase source program"
    and exponent: "5 \<le> p" and phase: "p mod 924 = phase"
  shows "comma_finite_program_duration p source program = comma_symbolic_sector_duration p source"
    "j \<le> comma_finite_program_duration p source program \<Longrightarrow>
      comma_finite_program_point p source program j = comma_symbolic_sector_point p source j"
proof -
  have kind: "(\<exists>f delta offset h period width germ entry near.
      source = Comma_Entry f delta offset \<and>
      program = Comma_Entry_Program h period width germ entry near \<and>
      comma_entry_program_checked phase f delta offset h period width germ entry near) \<or>
    (\<exists>f delta h germ near. source = Comma_Near f delta h \<and>
      program = Comma_Near_Program germ near \<and> comma_near_program_checked f h germ near)"
    using checked by (cases source; cases program; auto)
  have near_duration: "comma_finite_program_duration p (Comma_Near f delta h) (Comma_Near_Program germ near) =
      comma_symbolic_sector_duration p (Comma_Near f delta h)"
    if "comma_near_program_checked f h germ near" for f delta h germ near
    by (rule comma_near_program_exact(1)[OF that, where j=0]) simp
  show "comma_finite_program_duration p source program = comma_symbolic_sector_duration p source"
    using kind exponent phase comma_entry_program_exact(1) near_duration by metis
  assume cut: "j \<le> comma_finite_program_duration p source program"
  show "comma_finite_program_point p source program j = comma_symbolic_sector_point p source j"
    using kind exponent phase cut comma_entry_program_exact(2) comma_near_program_exact(2) by metis
qed

fun comma_programmed_descriptor_duration ::
  "nat \<Rightarrow> (comma_finite_position \<Rightarrow> comma_finite_sector_program) \<Rightarrow> comma_round_descriptor \<Rightarrow> nat" where
  "comma_programmed_descriptor_duration p programs (Comma_Descriptor_Stop source) =
    comma_finite_program_duration p source (programs source)"
| "comma_programmed_descriptor_duration p programs (Comma_Descriptor_Cross source successor) =
    Suc (comma_finite_program_duration p source (programs source))"
| "comma_programmed_descriptor_duration p programs (Comma_Descriptor_Next source successor tail) =
    Suc (comma_finite_program_duration p source (programs source)) + comma_programmed_descriptor_duration p programs tail"

fun comma_programmed_descriptor_point ::
  "nat \<Rightarrow> (comma_finite_position \<Rightarrow> comma_finite_sector_program) \<Rightarrow> comma_round_descriptor \<Rightarrow> nat \<Rightarrow> nat" where
  "comma_programmed_descriptor_point p programs (Comma_Descriptor_Stop source) j =
    comma_finite_program_point p source (programs source) j"
| "comma_programmed_descriptor_point p programs (Comma_Descriptor_Cross source successor) j =
    (if j \<le> comma_finite_program_duration p source (programs source)
      then comma_finite_program_point p source (programs source) j else comma_chart_value p successor)"
| "comma_programmed_descriptor_point p programs (Comma_Descriptor_Next source successor tail) j =
    (if j \<le> comma_finite_program_duration p source (programs source)
      then comma_finite_program_point p source (programs source) j
      else comma_programmed_descriptor_point p programs tail
        (j-Suc (comma_finite_program_duration p source (programs source))))"

lemma comma_descriptor_program_fold_exact:
  assumes checked: "list_all (\<lambda>source. comma_sector_program_checked phase source (programs source))
      (comma_program_descriptor_sources descriptor)"
    and exponent: "5 \<le> p" and phase: "p mod 924 = phase"
  shows "comma_programmed_descriptor_duration p programs descriptor = comma_descriptor_duration p descriptor"
    "j \<le> comma_programmed_descriptor_duration p programs descriptor \<Longrightarrow>
      comma_programmed_descriptor_point p programs descriptor j = comma_descriptor_point p descriptor j"
proof -
  have duration: "comma_programmed_descriptor_duration p programs d = comma_descriptor_duration p d"
    if "list_all (\<lambda>source. comma_sector_program_checked phase source (programs source))
      (comma_program_descriptor_sources d)" for d
    using that
    by (induction d) (auto intro: comma_checked_sector_program_sound(1)[OF _ exponent phase])
  show "comma_programmed_descriptor_duration p programs descriptor = comma_descriptor_duration p descriptor"
    by (rule duration[OF checked])
  have cuts: "comma_programmed_descriptor_point p programs d i = comma_descriptor_point p d i"
    if "list_all (\<lambda>source. comma_sector_program_checked phase source (programs source))
      (comma_program_descriptor_sources d)"
      "i \<le> comma_programmed_descriptor_duration p programs d" for d i
    using that
  proof (induction d arbitrary: i)
    case (Comma_Descriptor_Stop source)
    then show ?case using comma_checked_sector_program_sound(2)[OF _ exponent phase, where j=i] by simp
  next
    case (Comma_Descriptor_Cross source successor)
    have local_checked: "comma_sector_program_checked phase source (programs source)"
      using Comma_Descriptor_Cross.prems by simp
    have eq: "comma_finite_program_duration p source (programs source) = comma_symbolic_sector_duration p source"
      by (rule comma_checked_sector_program_sound(1)[OF local_checked exponent phase])
    show ?case using comma_checked_sector_program_sound(2)[OF local_checked exponent phase, where j=i] eq by auto
  next
    case (Comma_Descriptor_Next source successor tail)
    have local_checked: "comma_sector_program_checked phase source (programs source)"
      and tail_checked: "list_all (\<lambda>source. comma_sector_program_checked phase source (programs source))
        (comma_program_descriptor_sources tail)" using Comma_Descriptor_Next.prems by simp_all
    have eq: "comma_finite_program_duration p source (programs source) = comma_symbolic_sector_duration p source"
      by (rule comma_checked_sector_program_sound(1)[OF local_checked exponent phase])
    show ?case using Comma_Descriptor_Next.IH[OF tail_checked]
      comma_checked_sector_program_sound(2)[OF local_checked exponent phase, where j=i]
      Comma_Descriptor_Next.prems(2) eq by (auto; arith)
  qed
  show "j \<le> comma_programmed_descriptor_duration p programs descriptor \<Longrightarrow>
      comma_programmed_descriptor_point p programs descriptor j = comma_descriptor_point p descriptor j"
    using cuts[OF checked] .
qed

ML \<open>
  val checked = @{thms comma_entry_program_reuse_fold_input comma_checked_sector_program_sound
    comma_descriptor_program_fold_exact comma_sector_program_checked_admitted};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Finite descriptor program fold"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
