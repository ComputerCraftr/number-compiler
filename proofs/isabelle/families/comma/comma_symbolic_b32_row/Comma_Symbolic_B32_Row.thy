theory Comma_Symbolic_B32_Row
  imports Comma_Symbolic_B32_Branches.Comma_Symbolic_B32_Branches
    Comma_Symbolic_Near_Source.Comma_Source_Class_Iteration
begin

text \<open>Construct the complete bad-row projection for the first admitted
source class. Each local source clock branch is proved independently and
assembled through the exact guarded-branch equations. This result is a
single source atom, not the complete B32 closure.\<close>

ML_file "guarded_bad_row.ML"

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_B32_Row"
    "source-row" (SOME 0) NONE "guarded-row" (fn parent =>
  let
    val ctxt = Local_Theory.target_of lthy
    val atom = hd @{thms comma_guarded_bad_atom_programs}
    val (source,target) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of atom))
    val zero = HOLogic.mk_number @{typ nat} 0
    val expected_source = @{term comma_guarded_bad_rows} $ (@{term comma_guarded_decade_atom} $ zero)
    val _ = if source aconv expected_source then () else error "first atom is not class zero"
    val (head,args) = strip_comb target
    val (program,shift,support) = (case args of [p,s,g] => (p,s,g)
      | _ => error "guarded atom did not bind a round request")
    val _ = if head = @{term comma_guarded_bad_round_rows} andalso shift aconv zero andalso
        support aconv @{term "mask 924 :: nat"} then ()
      else error "guarded atom has a foreign source request"
    val builder = Comma_Guarded_Bad_Row.make ctxt parent
    val phase_class = #guard (#guards builder) 1 0 0
    val full_eq = Thm.transitive (Thm.symmetric (mk_meta_eq @{thm comma_guard_full_phase})) phase_class
    val full_bits = Thm.term_of (Thm.rhs_of full_eq)
    val round = #issue builder program shift full_bits
    val round_function = @{term comma_guarded_bad_round_rows} $ program $ shift
    val support_eq = Thm.combination (Thm.reflexive (Thm.cterm_of ctxt round_function)) full_eq
    val result = Thm.transitive (atom RS @{thm eq_reflection})
      (Thm.transitive support_eq (round RS @{thm eq_reflection})) RS @{thm meta_eq_to_obj_eq}
    val (left, right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of result))
    val _ = if left aconv expected_source andalso null (Thm.hyps_of result) andalso
        Thm.nprems_of result = 0 then () else error "completed source row changed its request"
    val rows = HOLogic.dest_list right
    val _ = Output.physical_stderr ("B32 class=0 row_entries=" ^ Int.toString (length rows) ^
      " " ^ #counts builder () ^ "\n")
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_guarded_class_zero_bad_row", []), [result]) lthy
  in lthy' end)
\<close>

ML \<open>
  val checked = @{thms comma_guarded_class_zero_bad_row};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Class-zero source bad row"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "source bad row depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "source bad row contains skipped proofs" else ();
\<close>
end
