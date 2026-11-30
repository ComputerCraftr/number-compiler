theory Comma_Symbolic_Source_Live_N7_Control
  imports Comma_Symbolic_Source_Point_Compiler.Comma_Symbolic_Source_Point_Compiler
begin

text \<open>The proposed result is accepted only when the local source
program produces the exact equation in the kernel. No graph or fixed-horizon
provider participates in this point proof.\<close>

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val phase = @{term "12::nat"};
  val source = @{term "(Comma_N,7,12)::comma_boundary_state"};
  val raw_binding = nth @{thms comma_boundary_source_programs} 5;
  val binding = Drule.infer_instantiate ctxt [(("phase",0),Thm.cterm_of ctxt phase)] raw_binding;
  val (binding_lhs,binding_rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of binding));
  val expected_binding = @{term comma_semantic_port_program_of_source} $ (@{term comma_finite_initial} $ source);
  val _ = if binding_lhs aconv expected_binding andalso null (Thm.hyps_of binding) andalso
    Thm.nprems_of binding = 0 andalso null (Thm.tpairs_of binding) then ()
    else error "N7 program binding changed exact source";
  val program = (case binding_rhs of Const (name,_) $ value =>
      if name = @{const_name Some} then value else error "N7 program missing"
    | _ => error "N7 program binding not literal");
  val valid = Goal.prove ctxt [] []
    (HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ source))
    (fn {context,...} => simp_tac (context |> Simplifier.add_simps @{thms comma_boundary_valid_def}) 1);
  val bridge = @{thm comma_point_boundary_program_exact} OF [valid,binding];
  val compact = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
    @{thms snd_conv comma_finite_initial_def};
  val bridge = Conv.fconv_rule (Simplifier.rewrite compact) bridge |> mk_meta_eq;
  val issuer = Comma_Source_Point_Round.make ctxt "Comma_Symbolic_Source_Live_N7_Control" 7;
  val computed = Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Source_Live_N7_Control"
    "source-point" (SOME 7) NONE "round-control"
    (fn _ => #issue issuer phase program @{term "0::nat"});
  val result = Thm.transitive (Thm.symmetric bridge) computed;
  val expected = @{term "comma_decisive_endpoint_round 12 (Comma_Near 6 0 1)"};
  val outcome = @{term "Comma_Round_Cross (Comma_Entry 1 1 2)"};
  val _ = if Thm.term_of (Thm.lhs_of result) aconv expected andalso
      Thm.term_of (Thm.rhs_of result) aconv outcome andalso null (Thm.hyps_of result) andalso
      Thm.nprems_of result = 0 andalso null (Thm.tpairs_of result) then ()
    else error "N7 source control does not match the untrusted crossing proposal";
  val (_,next) = Local_Theory.note ((Binding.name "comma_source_live_n7_control12",[]),
    [result RS @{thm meta_eq_to_obj_eq}]) lthy;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_source_live_n7_control12};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N7 actual source point control"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
