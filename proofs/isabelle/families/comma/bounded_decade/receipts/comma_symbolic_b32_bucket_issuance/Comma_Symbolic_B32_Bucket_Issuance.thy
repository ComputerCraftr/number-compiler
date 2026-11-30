theory Comma_Symbolic_B32_Bucket_Issuance
  imports Comma_Symbolic_B32_Index_Mask.Comma_Symbolic_B32_Index_Mask
begin

lemma comma_source_literal_drop_suc:
  "drop (Suc n) (xs :: 'a list) = tl (drop n xs)"
  by (simp add: drop_Suc drop_tl)

ML \<open>
  val checked = @{thms comma_source_literal_drop_suc};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Literal source drop"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths @
      ["Comma_C1_", "comma_c1_", "comma_round_close"]) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "literal drop uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "literal drop skips proof" else ();
\<close>

ML_file "literal_reindex.ML"
ML_file "bucket_issuance.ML"

ML \<open>
  val builder = Comma_Source_Bucket_Issuance.make @{context} "Comma_Symbolic_B32_Bucket_Issuance" 0;
  val input = @{term "[Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 1,
    Comma_Source_Goto (Comma_Entry_Core_Program 2 0 0 Comma_Core_21) 0 4,
    Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 2]"};
  val expected = @{term "[Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 3,
    Comma_Source_Goto (Comma_Entry_Core_Program 2 0 0 Comma_Core_21) 0 4]"};
  val {frontier,theorem} = #group builder input NONE;
  val _ = if frontier aconv expected then () else error "source bucket did not merge matching keys";
  val _ = if null (Thm_Deps.all_oracles [theorem]) then () else error "source bucket uses oracle";
  val _ = if Thm_Deps.has_skip_proof [theorem] then error "source bucket skips proof" else ();
  val _ = Comma_Proof_Profile.report (#counts builder ());
\<close>
end
