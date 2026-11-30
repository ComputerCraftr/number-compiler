theory Comma_Symbolic_B32_Frontier_Issuance
  imports Comma_Symbolic_B32_Frontier.Comma_Symbolic_B32_Frontier
    Comma_Symbolic_B32_Clock.Comma_Symbolic_B32_Clock
begin

ML_file "source_frontier.ML"

ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Source frontier certificate rules"
    @{thms comma_source_insert_phase_equiv comma_source_group_phase_equiv};
\<close>

ML \<open>
  val builder = Comma_Source_Frontier_Issuance.make @{context};
  val item = @{term "Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 1"};
  val prior = @{term "[Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 2]"};
  val expected = @{term "[Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 3]"};
  val {frontier,theorem,...} = #issue builder item prior;
  val _ = if frontier aconv expected then () else error "frontier did not merge matching requests";
  val input = @{term "[Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 1,
    Comma_Source_Goto (Comma_Entry_Core_Program 1 0 0 Comma_Core_23) 0 2]"};
  val grouped = #group builder input;
  val _ = if #frontier grouped aconv expected then () else error "frontier fold did not group requests";
  val _ = if null (Thm_Deps.all_oracles [theorem,#theorem grouped]) then () else error "frontier uses oracle";
  val _ = if Thm_Deps.has_skip_proof [theorem,#theorem grouped] then error "frontier skips proof" else ();
\<close>
end
