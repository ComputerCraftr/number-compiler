theory Comma_Symbolic_B32_Seed_One
  imports Comma_Symbolic_B32_Row.Comma_Symbolic_B32_Row
    Comma_Symbolic_Near_Source.Comma_Source_Class_Iteration
    Comma_Symbolic_B32_Support_Projection.Comma_Symbolic_B32_Support_Projection
begin

text \<open>Construct the complete bad-row projection for the first admitted
source class. Each local source clock branch is proved independently and
assembled through the exact guarded-branch equations. This result is a
single source atom, not the complete B32 closure.\<close>

lemma comma_seed_projection:
  assumes source: "comma_guarded_bad_rows (comma_guarded_decade_atom cid) = rows"
  shows "comma_guarded_phase_equiv (comma_guarded_project_support (mask 924) rows)
    (comma_guarded_bad_rows (comma_guarded_decade_atom cid))"
  using source
  by (auto simp: comma_guarded_phase_equiv_def comma_guarded_project_support_point bit_mask_iff)


local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_B32_Seed_One"
    "source-row" (SOME 1) NONE "guarded-row" (fn parent =>
  let
    val ctxt = Local_Theory.target_of lthy
    val atom = nth @{thms comma_guarded_bad_atom_programs} 1
    val (source,target) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of atom))
    val zero = HOLogic.mk_number @{typ nat} 0
    val expected_source = @{term comma_guarded_bad_rows} $ (@{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} 1)
    val _ = if source aconv expected_source then () else error "seed atom is not class one"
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
    val _ = Output.physical_stderr ("B32 class=1 row_entries=" ^ Int.toString (length rows) ^
      " " ^ #counts builder () ^ "\n")
    val mask = Thm.term_of (Thm.rhs_of full_eq)
    fun guard_fact pair =
      let val (guard,_) = HOLogic.dest_prod pair
      in #theorem (#mask_and (#guards builder) guard mask) end
    val masks = map guard_fact rows
    val seed = @{thm comma_seed_projection} OF [result]
    val seed_context = Comma_Entry_Arithmetic.natural_context ctxt |>
      Simplifier.add_simps (@{thms comma_guarded_project_support_def list.map filter.simps prod.case} @
        (full_eq :: masks))
    val published = Conv.fconv_rule (Simplifier.rewrite seed_context) seed
    val (seed_head,seed_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of published))
    val (seed_rows,seed_source) = (case seed_args of [r,source] => (r,source)
      | _ => error "seed theorem has foreign shape")
    val _ = if seed_head = @{term comma_guarded_phase_equiv} andalso
      seed_source aconv expected_source then () else error "seed source changed"
    val _ = List.app (fn cell => let
      val (guard,out) = HOLogic.dest_prod cell
      val _ = HOLogic.dest_number guard
      val (head,args) = strip_comb out
      val _ = (case (head,args) of
        (Const (name,_),[child]) => if name = @{const_name Comma_Guarded_Live}
          then ignore (HOLogic.dest_number child) else error "foreign seed outcome"
      | (Const (name,_),[]) => if name = @{const_name Comma_Guarded_Invalid}
          then () else error "foreign seed outcome"
      | _ => error "seed output is not closed")
      in () end) (HOLogic.dest_list seed_rows)
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_guarded_seed_one", []), [published]) lthy
  in lthy' end)
\<close>

ML \<open>
  val checked = @{thms comma_guarded_seed_one};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Class-one source bad row"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "source bad row depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "source bad row contains skipped proofs" else ();
\<close>
end
