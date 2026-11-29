theory Comma_Symbolic_Boundary_Receiver_Issuer
  imports Comma_Symbolic_Boundary_Receiver.Comma_Symbolic_Boundary_Receiver
begin

ML_file "boundary_receiver_issuer.ML"

ML \<open>
  val ctxt = @{context};
  val engine = Comma_Boundary_Receiver_Issuer.make ctxt "Comma_Symbolic_Boundary_Receiver_Issuer";
  val raw = @{term "[(1,Comma_Round_Fork 2 0),(2,Comma_Round_Cross (Comma_Entry 1 1 0))]::(nat \<times> comma_round_result) list"};
  val empty = @{term "[]::comma_guarded_row"};
  val target = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val receivers = HOLogic.mk_list @{typ comma_guarded_row} (target :: replicate 45 empty);
  val {mapped,joined,...} = #prepare engine raw receivers;
  val result = HOLogic.dest_list (Thm.term_of (Thm.rhs_of joined));
  val fork = @{term "(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2))::nat \<times> comma_guarded_decade"};
  val landmine = @{term "(2,Comma_Guarded_Stop 1 Comma_Terminal_Landmine)::nat \<times> comma_guarded_decade"};
  val _ = if exists (fn c => c aconv fork) result andalso exists (fn c => c aconv landmine) result
    then () else error "boundary receiver fixture changed exact typed outputs";
  val _ = if null (Thm_Deps.all_oracles [mapped,joined]) andalso not (Thm_Deps.has_skip_proof [mapped,joined])
    then () else error "boundary receiver fixture uses oracle or skipped proof";
  val checked = @{thms comma_boundary_sparse_stop_exact};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Boundary receiver issuer foundation"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
