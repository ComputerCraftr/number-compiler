theory Comma_Symbolic_Source_Live_N7_Follow
  imports Comma_Symbolic_Source_Live_N7_Control.Comma_Symbolic_Source_Live_N7_Control
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val position = @{term "Comma_Entry 1 0 2"};
  val request = @{term comma_semantic_port_program_of_source} $ position;
  val constructor = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
    @{thms comma_semantic_port_program_of_entry comma_sector_entry_bound_def
      comma_entry_control_program_def comma_finite_period_fast_def comma_core_lift_parameters
      comma_phase_core_of_modulus_def nth_Cons' nth_Cons_0 gcd_nat.simps option.map};
  val binding_meta = Simplifier.rewrite constructor (Thm.cterm_of ctxt request);
  val _ = if Thm.term_of (Thm.lhs_of binding_meta) aconv request andalso
      null (Thm.hyps_of binding_meta) andalso Thm.nprems_of binding_meta = 0 andalso
      null (Thm.tpairs_of binding_meta) then () else error "entry program request changed";
  val program = (case Thm.term_of (Thm.rhs_of binding_meta) of Const (name,_) $ value =>
    if name = @{const_name Some} then value else error "entry program missing"
    | _ => error "entry program did not reduce");
  val offset = @{lemma "(2::nat) \<le> 90" by simp};
  val bridge = @{thm comma_point_entry_program_exact} OF
    [offset, binding_meta RS @{thm meta_eq_to_obj_eq}];
  val phase = @{term "13::nat"};
  val bridge = Drule.infer_instantiate ctxt [(("phase",0),Thm.cterm_of ctxt phase)] bridge |> mk_meta_eq;
  val issuer = Comma_Source_Point_Round.make ctxt "Comma_Symbolic_Source_Live_N7_Follow" 7;
  val computed = Comma_Proof_Profile.semantic_scope "Comma_Symbolic_Source_Live_N7_Follow"
    "source-point" (SOME 7) NONE "round-control"
    (fn _ => #issue issuer phase program @{term "0::nat"});
  val result = Thm.transitive (Thm.symmetric bridge) computed;
  val _ = if Thm.term_of (Thm.lhs_of result) aconv
      @{term "comma_decisive_endpoint_round 13 (Comma_Entry 1 0 2)"} andalso
      Thm.term_of (Thm.rhs_of result) aconv @{term "Comma_Round_Fork 2 0"} andalso
      null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso null (Thm.tpairs_of result)
    then () else error "N7 follow-up does not match the fork proposal";
  val (_,next) = Local_Theory.note ((Binding.name "comma_source_live_n7_control13",[]),
    [result RS @{thm meta_eq_to_obj_eq}]) lthy;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_source_live_n7_control13};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N7 second actual source point"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
