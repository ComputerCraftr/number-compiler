theory Comma_Compiled_Point_Elapsed
  imports Comma_Source_Trace_Elapsed.Comma_Source_Trace_Elapsed
    Comma_Compiled_Round_Contract.Comma_Compiled_Round_Contract
begin

fun comma_source_round_phase_chain :: "nat \<Rightarrow> (nat \<times> comma_finite_position) list \<Rightarrow> bool" where
  "comma_source_round_phase_chain p [] = True"
| "comma_source_round_phase_chain p ((phase,source)#tail) =
    (phase = p mod 924 \<and> comma_source_round_phase_chain (Suc p) tail)"

lemma comma_point_round_requests_phase_chain:
  assumes "phase = p mod 924"
  shows "comma_source_round_phase_chain p (comma_point_round_requests phase source crossings)"
  using assms
proof (induction crossings arbitrary: phase p source)
  case 0
  then show ?case by simp
next
  case (Suc crossings)
  have next_phase: "(phase+1) mod 924 = Suc p mod 924"
    using mod_Suc_eq[of p 924] Suc.prems by simp
  show ?case
    using Suc.IH[OF next_phase] Suc.prems by (auto split: comma_round_result.splits comma_finite_position.splits)
qed

fun comma_compiled_point_elapsed :: "nat \<Rightarrow> comma_compiled_round list \<Rightarrow> nat" where
  "comma_compiled_point_elapsed p [] = 0"
| "comma_compiled_point_elapsed p ((descriptor,table)#tail) =
    comma_programmed_descriptor_duration p (\<lambda>key. the (map_of table key)) descriptor +
    comma_compiled_point_elapsed (Suc p) tail"

lemma comma_compiled_point_elapsed_chain:
  assumes checked: "comma_compiled_point_checked requests programs"
    and phases: "comma_source_round_phase_chain p requests"
    and exponent: "5 \<le> p"
  shows "comma_compiled_point_elapsed p programs = comma_source_rounds_elapsed p requests"
  using checked phases exponent
proof (induction requests arbitrary: programs p)
  case Nil
  then have "programs=[]" by (simp add: comma_compiled_point_checked_def)
  then show ?case by simp
next
  case (Cons request tail)
  obtain phase source where request: "request=(phase,source)" by (cases request) blast
  obtain descriptor table remaining where programs: "programs=(descriptor,table)#remaining"
    using Cons.prems(1) by (cases programs) (auto simp: comma_compiled_point_checked_def)
  have round: "comma_compiled_round_checked phase source descriptor table"
    and rest: "comma_compiled_point_checked tail remaining"
    using Cons.prems(1) request programs by (simp_all add: comma_compiled_point_checked_def)
  have phase: "p mod 924 = phase" and next_phases: "comma_source_round_phase_chain (Suc p) tail"
    using Cons.prems(2) request by auto
  have next_exponent: "5 \<le> Suc p" using Cons.prems(3) by simp
  note exact = comma_compiled_round_exact(1)[OF round Cons.prems(3) phase]
  note remaining = Cons.IH[OF rest next_phases next_exponent]
  show ?case by (simp only: request programs comma_compiled_point_elapsed.simps
    comma_source_rounds_elapsed.simps exact remaining)
qed

theorem comma_compiled_point_elapsed_exact:
  assumes checked: "comma_compiled_point_checked
      (comma_point_round_requests phase source crossings) programs"
    and exponent: "5 \<le> p" and phase: "phase = p mod 924"
  shows "comma_compiled_point_elapsed p programs =
    comma_source_rounds_elapsed p (comma_point_round_requests phase source crossings)"
  by (rule comma_compiled_point_elapsed_chain[OF checked
    comma_point_round_requests_phase_chain[OF phase] exponent])

corollary comma_compiled_point_first_stop_path:
  assumes checked: "comma_compiled_point_checked
      (comma_point_round_requests phase source crossings) programs"
    and trace: "comma_source_point_trace phase source crossings terminal"
    and exponent: "5 \<le> p" and admitted: "comma_round_admitted source"
    and phase: "phase = p mod 924"
  obtains final_source endpoint duration where
    "comma_round_admitted final_source"
    "comma_symbolic_round_receipt (p+crossings) final_source =
      (duration,endpoint,comma_source_trace_terminal_result terminal)"
    "comma_unique_literal_path (comma_compiled_point_elapsed p programs)
      (comma_chart_value p source) (comma_chart_value (p+crossings) endpoint)"
  using comma_source_trace_elapsed_exact[OF trace exponent admitted phase]
    comma_compiled_point_elapsed_exact[OF checked exponent phase]
  by metis

ML \<open>
  val checked = @{thms comma_compiled_point_elapsed_exact comma_compiled_point_first_stop_path};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Compiled point exact first stop"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
