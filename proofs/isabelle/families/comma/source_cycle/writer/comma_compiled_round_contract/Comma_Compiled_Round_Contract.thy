theory Comma_Compiled_Round_Contract
  imports Comma_Descriptor_Program_Fold.Comma_Descriptor_Program_Fold
begin

definition comma_compiled_round_checked ::
  "nat \<Rightarrow> comma_finite_position \<Rightarrow> comma_round_descriptor \<Rightarrow>
    (comma_finite_position \<times> comma_finite_sector_program) list \<Rightarrow> bool" where
  "comma_compiled_round_checked phase source descriptor programs \<longleftrightarrow>
    phase < 924 \<and> comma_round_admitted source \<and>
    descriptor = comma_source_round_descriptor phase source \<and>
    list_all (\<lambda>key. case map_of programs key of
      None \<Rightarrow> False | Some program \<Rightarrow> comma_sector_program_checked phase key program)
      (comma_program_descriptor_sources descriptor)"

theorem comma_compiled_round_exact:
  assumes checked: "comma_compiled_round_checked phase source descriptor programs"
    and exponent: "5 \<le> p" and phase: "p mod 924 = phase"
  defines "lookup \<equiv> \<lambda>key. the (map_of programs key)"
  shows "comma_programmed_descriptor_duration p lookup descriptor = fst (comma_symbolic_round_receipt p source)"
    "j \<le> comma_programmed_descriptor_duration p lookup descriptor \<Longrightarrow>
      comma_programmed_descriptor_point p lookup descriptor j = comma_symbolic_round_point p source j"
proof -
  have admitted: "comma_round_admitted source" and bounded: "phase < 924"
    and descriptor: "descriptor = comma_source_round_descriptor phase source"
    and valid: "list_all (\<lambda>key. case map_of programs key of None \<Rightarrow> False
      | Some program \<Rightarrow> comma_sector_program_checked phase key program)
      (comma_program_descriptor_sources descriptor)"
    using checked by (auto simp: comma_compiled_round_checked_def)
  have source_programs: "list_all (\<lambda>key. comma_sector_program_checked phase key (lookup key))
      (comma_program_descriptor_sources descriptor)"
    using valid by (auto simp: lookup_def list_all_iff split: option.splits)
  have same: "comma_source_round_descriptor phase source = comma_source_round_descriptor p source"
    by (rule comma_source_round_descriptor_phase_congruent) (use bounded phase in simp)
  note fold = comma_descriptor_program_fold_exact[OF source_programs exponent phase]
  note native = comma_source_round_descriptor_exact[OF admitted, of p]
  show "comma_programmed_descriptor_duration p lookup descriptor = fst (comma_symbolic_round_receipt p source)"
    using fold(1) native descriptor same by simp
  assume cut: "j \<le> comma_programmed_descriptor_duration p lookup descriptor"
  show "comma_programmed_descriptor_point p lookup descriptor j = comma_symbolic_round_point p source j"
    using fold(2)[OF cut] native descriptor same by simp
qed


type_synonym comma_compiled_round =
  "comma_round_descriptor \<times> (comma_finite_position \<times> comma_finite_sector_program) list"

definition comma_compiled_point_checked ::
  "(nat \<times> comma_finite_position) list \<Rightarrow> comma_compiled_round list \<Rightarrow> bool" where
  "comma_compiled_point_checked requests programs \<longleftrightarrow>
    list_all2 (\<lambda>(phase,source) (descriptor,table).
      comma_compiled_round_checked phase source descriptor table) requests programs"

lemma comma_compiled_point_nil: "comma_compiled_point_checked [] []"
  by (simp add: comma_compiled_point_checked_def)

lemma comma_compiled_point_cons:
  assumes "comma_compiled_round_checked phase source descriptor table"
    and "comma_compiled_point_checked requests programs"
  shows "comma_compiled_point_checked ((phase,source)#requests) ((descriptor,table)#programs)"
  using assms by (simp add: comma_compiled_point_checked_def)

lemma comma_compiled_points_nil: "list_all2 comma_compiled_point_checked [] []"
  by simp

lemma comma_compiled_points_cons:
  assumes "comma_compiled_point_checked request programs"
    and "list_all2 comma_compiled_point_checked requests rest"
  shows "list_all2 comma_compiled_point_checked (request#requests) (programs#rest)"
  using assms by simp

ML \<open>
  val checked = @{thms comma_compiled_round_exact comma_compiled_point_nil comma_compiled_point_cons
    comma_compiled_points_nil comma_compiled_points_cons};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled round exact cut contract"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
