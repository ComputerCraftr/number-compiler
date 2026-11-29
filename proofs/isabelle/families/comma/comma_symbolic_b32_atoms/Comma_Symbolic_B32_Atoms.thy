theory Comma_Symbolic_B32_Atoms
  imports Comma_Symbolic_B32_Programs.Comma_Symbolic_B32_Programs
begin

text \<open>Bind each source-class program equation to the actual filtered atom
being compiled. These exact equations retain every live and invalid guard;
physical Stop labels remain in the unfiltered source atom.\<close>

lemma comma_guarded_bad_atom_for_source_program:
  assumes source: "comma_semantic_phase_program_for_class cid = Some program"
  shows "comma_guarded_bad_rows (comma_guarded_decade_atom cid) =
    comma_guarded_bad_round_rows program 0 (mask 924)"
  by (simp only: comma_guarded_bad_atom_from_round source option.case)

local_setup \<open>fn lthy =>
  let
    val source_facts = @{thms comma_guarded_source_programs}
    fun bind (cid, source) =
      Comma_Proof_Profile.progress_scope "Comma_Symbolic_B32_Atoms"
        "source-atom" (SOME cid) NONE "guarded-row" (fn _ =>
        let
          val source_conclusion = HOLogic.dest_Trueprop (Thm.prop_of source)
          val (request, option_program) = HOLogic.dest_eq source_conclusion
          val expected_request = @{term comma_semantic_phase_program_for_class} $
            HOLogic.mk_number @{typ nat} cid
          val _ = if request aconv expected_request then ()
            else error "source program table order does not match class identity"
          val program = (case option_program of
              Const (name, _) $ value => if name = @{const_name Some} then value
                else error "source program is absent"
            | _ => error "source program is not a closed option")
          val expected_left = @{term comma_guarded_bad_rows} $
            (@{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} cid)
          val expected_right = @{term comma_guarded_bad_round_rows} $ program $
            HOLogic.mk_number @{typ nat} 0 $ @{term "mask 924 :: nat"}
          val expected = HOLogic.mk_Trueprop (HOLogic.mk_eq (expected_left, expected_right))
          val theorem = @{thm comma_guarded_bad_atom_for_source_program} OF [source]
          val _ = if Thm.prop_of theorem aconv expected andalso
              null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0
            then () else error "guarded source atom lost its program binding"
        in theorem end)
    val results = map_index bind source_facts
    val _ = if length results = 46 then () else error "source atom table is incomplete"
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_guarded_bad_atom_programs", []), results) lthy
  in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_bad_atom_for_source_program comma_guarded_bad_atom_programs};
  val _ = if length checked = 47 then () else error "source atom bindings are incomplete";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "Guarded source atom bindings"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "source atom bindings depend on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked then
    error "source atom bindings contain skipped proofs" else ();
\<close>
end
