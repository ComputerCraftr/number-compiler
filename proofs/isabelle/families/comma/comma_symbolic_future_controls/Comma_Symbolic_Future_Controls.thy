theory Comma_Symbolic_Future_Controls
  imports Comma_Symbolic_Future_Class_Table.Comma_M204_Candidate_Table
begin

ML_file "m204_control_proposal.ML"

local_setup \<open>fn lthy =>
  let
    val digits = Comma_M204_Control_Proposal.digits
    val _ = if length digits = 4716 then () else error "Unexpected M204 control count"
    fun terminal 0 = @{term Comma_Terminal_Landmine}
      | terminal digit = if 2 <= digit andalso digit <= 9 then
          @{term Comma_Terminal_Fork} $ HOLogic.mk_number @{typ nat} digit
        else error "Unexpected M204 Fork digit"
    val (table, lthy1) = Comma_CRT_Balanced_Table.make
      "comma_m204_candidate_controls" @{typ comma_decade_terminal} (map terminal digits) lthy
    val (_, lthy2) = Local_Theory.note
      ((Binding.name "comma_m204_candidate_controls_size", []), [#size table]) lthy1
  in lthy2 end
\<close>

ML \<open>
  val checked = @{thms comma_m204_candidate_controls_size};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 terminal control table shape" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "M204 terminal control table shape"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
