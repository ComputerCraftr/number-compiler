theory Comma_Symbolic_Full_Zero_Compact_Reuse_Pilot
  imports Comma_Symbolic_Full_Source_Selective_Zero.Comma_Symbolic_Full_Source_Selective_Zero
    Comma_Symbolic_Sparse_Compact_Real_Candidate.Comma_Symbolic_Sparse_Compact_Real_Candidate
    Comma_Symbolic_Full_Compact_Reuse.Comma_Symbolic_Full_Compact_Reuse
begin

text \<open>Reuse the checked class-zero Bad compaction and compact only its
actual typed Stop suffix. This pilot does not establish a full source vector.\<close>

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Full_Zero_Compact_Reuse_Pilot"
    "full-source-base" (SOME 0) NONE "base-row-compact" (fn _ =>
  let
    val ctxt = Local_Theory.target_of lthy
    val facts = @{thms comma_sparse_compact_real_candidate}
    val _ = if length facts = 2 then () else error "foreign Bad compact bundle"
    val {source,compact} = Comma_Full_Compact_Reuse.issue ctxt
      "Comma_Symbolic_Full_Zero_Compact_Reuse_Pilot" 0 @{thm comma_guarded_full_selective_0} (List.last facts)
    val (_,lthy') = Local_Theory.note ((Binding.name "comma_guarded_full_zero_compact_reuse",[]),
      [source,compact]) lthy
  in lthy' end)
\<close>

ML \<open>
  val checked = @{thms comma_guarded_full_zero_compact_reuse};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Real full class-zero compact reuse"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "real full compact reuse uses oracle or skipped proof";
\<close>
end
