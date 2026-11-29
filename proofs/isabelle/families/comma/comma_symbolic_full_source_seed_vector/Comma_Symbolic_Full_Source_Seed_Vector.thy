theory Comma_Symbolic_Full_Source_Seed_Vector
  imports Comma_Symbolic_Full_Source_Levels.Comma_Symbolic_Full_Source_Levels
    Comma_Symbolic_Sparse_Insert_Prefix.Comma_Symbolic_Sparse_Insert_Prefix
begin

ML_file "full_seed_vector.ML"

ML \<open>
  val ctxt = @{context};
  val reflexive = @{lemma "comma_guarded_phase_equiv ([]::comma_guarded_row) []"
    by (simp add: comma_guarded_phase_equiv_def)};
  val appended = @{lemma "comma_guarded_phase_equiv
      ([(1,Comma_Guarded_Invalid)] @ [(2,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)])
      ([(1,Comma_Guarded_Invalid)] @ [(2,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)])"
      by (simp add: comma_guarded_phase_equiv_def)};
  val normalized = Comma_Full_Source_Seed_Vector.normalize_receipt ctxt appended;
  val (_,normalized_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of normalized));
  val _ = (case normalized_args of [literal,_] =>
      if length (HOLogic.dest_list literal) = 2 then () else error "full seed append lost cells"
    | _ => error "full seed append changed proposition");
  val facts = replicate 46 reflexive;
  val {decoded,theorem} = Comma_Full_Source_Seed_Vector.assemble ctxt facts;
  val _ = if length decoded = 46 andalso null (Thm.hyps_of theorem) andalso
    Thm.nprems_of theorem = 0 then () else error "Full source vector fixture changed";
  val _ = (case Exn.capture (Comma_Full_Source_Seed_Vector.assemble ctxt) (tl facts) of
      Exn.Exn (ERROR _) => () | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "Full source vector accepted incomplete receipts");
  val _ = (case Exn.capture (Comma_Full_Source_Seed_Vector.seed_equivalence ctxt) facts of
      Exn.Exn (ERROR _) => () | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "Full source vector accepted foreign atom sources");
  val checked = @{thms comma_full_seed_equiv comma_full_levels_equiv comma_full_levels_select};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full source seed foundations"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles (normalized :: theorem :: checked)) andalso
    not (Thm_Deps.has_skip_proof (normalized :: theorem :: checked)) then ()
    else error "Full source vector fixture uses oracle or skipped proof";
\<close>
end
