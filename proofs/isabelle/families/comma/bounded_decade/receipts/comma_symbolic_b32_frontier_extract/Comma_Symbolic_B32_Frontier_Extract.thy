theory Comma_Symbolic_B32_Frontier_Extract
  imports Comma_Symbolic_B32_Frontier_Issuance.Comma_Symbolic_B32_Frontier_Issuance
    Comma_Symbolic_B32_Branches.Comma_Symbolic_B32_Branches
    Comma_Symbolic_Near_Source.Comma_Source_Class_Iteration
begin

ML_file "source_frontier_extract.ML"

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val builder = Comma_Source_Frontier_Extract.make ctxt
    val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192}
    val full = Thm.term_of (Thm.rhs_of (#guard guards 1 0 0))
    val {fragments,theorem} = #issue builder
      @{term "Comma_Entry_Core_Program 1 0 0 Comma_Core_23"} @{term "0::nat"} full
    val count = length (HOLogic.dest_list fragments)
    val _ = if count = 22 then () else error "class-zero first layer has foreign period"
    val _ = Output.physical_stderr ("B32 source first-layer fragments=" ^ Int.toString count ^ "\n")
    val (_,lthy') = Local_Theory.note ((Binding.name "comma_source_first_layer", []),[theorem]) lthy
  in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_source_first_layer};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact source first layer"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "source layer uses oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "source layer skips proof" else ();
\<close>
end
