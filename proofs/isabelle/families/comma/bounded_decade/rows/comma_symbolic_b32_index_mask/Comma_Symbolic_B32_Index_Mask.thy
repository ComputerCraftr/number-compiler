theory Comma_Symbolic_B32_Index_Mask
  imports Comma_Symbolic_B32_Frontier_Bucket.Comma_Symbolic_B32_Frontier_Bucket
begin

unbundle bit_operations_syntax

fun comma_source_index_mask :: "nat list \<Rightarrow> nat" where
  "comma_source_index_mask [] = 0"
| "comma_source_index_mask (index # indices) = set_bit index (comma_source_index_mask indices)"

lemma comma_source_index_mask_bit:
  "bit (comma_source_index_mask indices) index = (index \<in> set indices)"
  by (induction indices) (simp_all add: bit_set_bit_iff possible_bit_nat disj_commute eq_commute)

lemma comma_source_index_cover_from_mask:
  assumes "comma_source_index_mask indices = mask n"
  shows "set indices = {0..<n}"
proof (rule set_eqI)
  fix index
  have "bit (comma_source_index_mask indices) index = bit (mask n :: nat) index"
    using assms by simp
  then show "(index \<in> set indices) = (index \<in> {0..<n})"
    by (simp add: comma_source_index_mask_bit bit_mask_iff)
qed

ML \<open>
  val checked = @{thms comma_source_index_mask_bit comma_source_index_cover_from_mask};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Numeric source index coverage"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths @
      ["Comma_C1_", "comma_c1_", "comma_round_close"]) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "index mask uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "index mask skips proof" else ();
\<close>
ML_file "index_mask.ML"

ML \<open>
  val ctxt = @{context};
  val certifier = Comma_Source_Index_Mask.make ctxt;
  val indices = HOLogic.mk_list @{typ nat} (map (HOLogic.mk_number @{typ nat}) (rev (0 upto 63)));
  val stats = Comma_Proof_Profile.make_stage_totals "source_index_mask_smoke" ["coverage"];
  val checked = Comma_Proof_Profile.time_stage stats "coverage"
    (fn () => #certify certifier indices (HOLogic.mk_number @{typ nat} 64));
  val bad = HOLogic.mk_list @{typ nat} (map (HOLogic.mk_number @{typ nat}) [0,0]);
  val _ = (case Exn.capture (fn () => #certify certifier bad (HOLogic.mk_number @{typ nat} 2)) () of
      Exn.Exn (ERROR "index mask does not cover the requested range") => ()
    | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "incomplete index mask was accepted");
  val _ = if null (Thm_Deps.all_oracles [checked]) then () else error "index smoke uses oracle";
  val _ = if Thm_Deps.has_skip_proof [checked] then error "index smoke skips proof" else ();
  val _ = Comma_Proof_Profile.report (Comma_Proof_Profile.stage_profile_stats stats);
\<close>
end
