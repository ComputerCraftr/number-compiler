theory Comma_Symbolic_B32_Level2_Vector
  imports Comma_Symbolic_B32_Level_Generic.Comma_Symbolic_B32_Level_Generic
begin

local_setup \<open>fn lthy =>
let
  val previous = @{thm comma_guarded_b32_level_1};
  val _ = Comma_B32_Level_Generic.checked "Level1 predecessor" previous;
  val receiver = Thm.term_of (Thm.rhs_of previous);
  val _ = if length (HOLogic.dest_list receiver) = 46 then () else error "Level1 vector width is not 46";
  val ((vector,(_,definition)),next) = Local_Theory.define
    ((Binding.name "comma_b32_level1_receiver_vector",NoSyn),
     ((Binding.name "comma_b32_level1_receiver_vector_def",[]),receiver)) lthy;
  val morphism = Local_Theory.target_morphism next;
  val exact = Morphism.thm morphism definition;
  val _ = if Thm.term_of (Thm.lhs_of exact) aconv Morphism.term morphism vector then ()
    else error "Level1 receiver definition has foreign left side";
  val _ = if Thm.term_of (Thm.rhs_of exact) aconv receiver then ()
    else error "Level1 receiver definition has foreign right side";
  val _ = Comma_B32_Level_Generic.checked "Level1 receiver definition" exact;
in next end
\<close>

ML \<open>
  val checked = @{thms comma_b32_level1_receiver_vector_def};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual Level1 receiver definition"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
