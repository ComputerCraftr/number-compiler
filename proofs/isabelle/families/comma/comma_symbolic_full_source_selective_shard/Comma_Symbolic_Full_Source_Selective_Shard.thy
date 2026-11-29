theory Comma_Symbolic_Full_Source_Selective_Shard
  imports Comma_Symbolic_Full_Source_Selective_Compiler.Comma_Symbolic_Full_Source_Selective_Compiler
begin

text \<open>Each invocation consumes one already-proved bad seed and issues one
full typed seed. Separate sessions bound independent concrete issuances.\<close>

ML \<open>
structure Comma_Full_Selective_Shard =
struct
  fun bad_fact ctxt cid =
    if cid = 0 then
      @{thm comma_source_phase_sym} OF
        [@{thm comma_source_phase_from_eq} OF
          [Proof_Context.get_thm ctxt "comma_guarded_class_zero_bad_row"]]
    else if cid = 1 then Proof_Context.get_thm ctxt "comma_guarded_seed_one"
    else Proof_Context.get_thm ctxt ("comma_guarded_grouped_seed_" ^ Int.toString cid)

  fun publish session cid lthy =
    let
      val _ = if 0 <= cid andalso cid < 46 then () else error "invalid full selective shard class"
      val receipt = bad_fact (Local_Theory.target_of lthy) cid
    in Comma_Full_Selective_Seed.publish session cid receipt lthy end
end
\<close>
text \<open>Audit the checked kernel inputs to this issuer or encoding; this does not certify its generated data.\<close>
ML \<open>
  val checked = @{thms comma_source_phase_sym comma_source_phase_from_eq};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Kernel inputs" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Kernel inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
