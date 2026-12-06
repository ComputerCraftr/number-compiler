theory Comma_Branch_Period_Engine
  imports Comma_Selected_Return_Blocks.Comma_Selected_Return_Blocks
    Comma_Return_Engine.Comma_Return_Engine
begin

text \<open>The retained period checker shares the generic selected-block and
return engines.  Its concrete return proof is a separate instance.\<close>

ML_file "branch_termination_check.ML"
ML_file "branch_period_check.ML"

ML \<open>
  val checked = @{thms comma_selected_block_N_certified comma_selected_block_Z_certified};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Period engine generic block authorities are untrusted";
\<close>

end
