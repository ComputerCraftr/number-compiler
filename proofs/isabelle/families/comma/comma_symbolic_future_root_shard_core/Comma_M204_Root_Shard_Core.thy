theory Comma_M204_Root_Shard_Core
  imports Comma_Symbolic_Future_MDD_Root_Issuer_Core.Comma_M204_MDD_Root_Issuer_Core
    Comma_Symbolic_Future_Root_Table_Publisher.Comma_M204_Root_Table_Publisher
begin

text \<open>Indexed root issuance uses the existing exact node issuer and root
table publisher. Completed node and indexed-root receipts are retained only
in the parent Isabelle heap, checked again against their exact request before
reuse. A complete family table is published only after all sixteen receipts
exist; no graph or artifact is issued by these shards.\<close>

ML_file "root_shards.ML"

text \<open>Audit the checked kernel inputs to this issuer or encoding; this does not certify its generated data.\<close>
ML \<open>
  val checked = @{thms comma_m204_root_row_checkedI};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "Kernel inputs" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Kernel inputs"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
