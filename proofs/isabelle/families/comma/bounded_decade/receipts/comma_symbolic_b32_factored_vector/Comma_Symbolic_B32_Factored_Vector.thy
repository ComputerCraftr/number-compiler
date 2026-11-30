theory Comma_Symbolic_B32_Factored_Vector
  imports Comma_Symbolic_B32_Level_0.Comma_Symbolic_B32_Level_0
    Comma_Symbolic_B32_Receiver_Factor.Comma_Symbolic_B32_Receiver_Factor
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val seed = @{thm comma_guarded_b32_seed_level_zero};
  val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of seed));
  val seeds = (case args of [relation,rows,actual] =>
      if head aconv @{term "list_all2 :: (comma_guarded_row \<Rightarrow> comma_guarded_row \<Rightarrow> bool)
          \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list \<Rightarrow> bool"} andalso
        relation aconv @{term comma_guarded_phase_equiv} andalso actual aconv @{term "comma_guarded_bad_levels 0"}
      then rows else error "foreign source vector for Level1 pilot"
    | _ => error "foreign source vector shape for Level1 pilot");
  val _ = if null (Thm.hyps_of seed) andalso Thm.nprems_of seed = 0 andalso null (Thm.tpairs_of seed)
    then () else error "conditional Level1 seed vector";
  val previous = @{thm comma_guarded_b32_level_0};
  val expected_previous = @{term comma_sparse_levels} $ HOLogic.mk_number @{typ nat} 0 $ seeds;
  val _ = if Thm.term_of (Thm.lhs_of previous) aconv expected_previous andalso
      null (Thm.hyps_of previous) andalso Thm.nprems_of previous = 0 andalso null (Thm.tpairs_of previous)
    then () else error "Level1 pilot has foreign Level0 receipt";
  val receiver = Thm.term_of (Thm.rhs_of previous);
  val rows = HOLogic.dest_list receiver;
  val _ = if length rows = 46 then () else error "Level0 receiver vector is incomplete";
  val ((vector,(_,definition)),next) = Local_Theory.define
    ((Binding.name "comma_b32_level0_receiver_vector",NoSyn),
     ((Binding.name "comma_b32_level0_receiver_vector_def",[]),receiver)) lthy;
  val morphism = Local_Theory.target_morphism next;
  val exported_vector = Morphism.term morphism vector;
  val exact = Morphism.thm morphism definition;
  val _ = if Thm.term_of (Thm.lhs_of exact) aconv exported_vector then ()
    else error "factored vector definition has foreign left side";
  val _ = if Thm.term_of (Thm.rhs_of exact) aconv receiver then ()
    else error "factored vector definition has foreign Level0 right side";
  val _ = if null (Thm.hyps_of exact) then () else error "factored vector has hypotheses";
  val _ = if Thm.nprems_of exact = 0 then () else error "factored vector has premises";
  val _ = if null (Thm.tpairs_of exact) then () else error "factored vector has residual constraints";
in next end
\<close>

ML \<open>
  val checked = @{thms comma_b32_level0_receiver_vector_def};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual factored Level0 receiver vector"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
