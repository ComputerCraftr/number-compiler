theory Comma_Decisive_C1_Entry_Audit
  imports Comma_Decisive_Endpoint_Quotient.Comma_Decisive_Endpoint_Quotient
    Comma_AddSub_Entry_Core_Bridge.Comma_AddSub_Entry_Core_Bridge
begin

text \<open>The historical C1 representation remains available for audits;
the decisive endpoint authority instead proves the Entry key directly.\<close>

lemma comma_decisive_entry_clock_key_refines_core:
  assumes sector: "1\<le>f" "f\<le>9"
    and source_bound: "x\<le>98"
    and clock: "C=comma_cyclotomic_clock_of ((r+delta) mod 924)"
  shows "comma_decisive_entry_clock_key C f x =
    comma_addsub_entry_core_key (comma_c1_phase_of f x) r delta"
proof -
  have admitted: "comma_c1_phase_admitted (comma_c1_phase_of f x)"
    by (rule comma_c1_phase_of_admitted[OF sector])
  have decoded: "comma_c1_decode (c1_mod4 (comma_c1_phase_of f x))
      (c1_mod25 (comma_c1_phase_of f x)) = x"
    using source_bound by (simp add: comma_c1_phase_of_def comma_c1_decode_residue)
  have legacy: "comma_addsub_entry_core_key (comma_c1_phase_of f x) r delta =
      comma_entry_diagonal_key f r delta x"
    using comma_addsub_entry_core_key_refines[OF admitted, of r delta] decoded
    by (simp add: comma_c1_phase_of_def comma_c1_decode_residue)
  show ?thesis using comma_decisive_entry_clock_key_refines_diagonal[OF sector clock] legacy by simp
qed

ML \<open>
  val checked = @{thms comma_decisive_entry_clock_key_refines_core};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "historical C1 entry audit uses oracle or skipped proof";
\<close>
end
