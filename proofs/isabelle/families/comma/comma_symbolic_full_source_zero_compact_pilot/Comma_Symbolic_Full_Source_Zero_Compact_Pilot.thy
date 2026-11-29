theory Comma_Symbolic_Full_Source_Zero_Compact_Pilot
  imports Comma_Symbolic_Full_Source_Selective_Zero.Comma_Symbolic_Full_Source_Selective_Zero
    Comma_Symbolic_Sparse_Insert_Prefix.Comma_Symbolic_Sparse_Insert_Prefix
    Comma_Symbolic_Full_Source_Seed_Vector.Comma_Symbolic_Full_Source_Seed_Vector
begin

text \<open>This pilot compacts the actual checked full typed class-zero atom.
It does not assume the remaining classes or a full receiver level.\<close>

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val source = Comma_Full_Source_Seed_Vector.normalize_receipt ctxt @{thm comma_guarded_full_selective_0};
  val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of source));
  val (row,actual) = (case args of [r,a] => (r,a) | _ => error "full class-zero source has foreign shape");
  val expected = @{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} 0;
  val _ = if head aconv @{term comma_guarded_phase_equiv} andalso actual aconv expected andalso
      null (Thm.hyps_of source) andalso Thm.nprems_of source = 0 andalso null (Thm.tpairs_of source)
    then () else error "full class-zero source is conditional or has wrong atom";
  val input = HOLogic.dest_list row;
  val _ = Output.physical_stderr ("full source compact class=0 input_cells=" ^ Int.toString (length input) ^ "\n");
  val session = "Comma_Symbolic_Full_Source_Zero_Compact_Pilot";
  val issuer = Comma_Sparse_Insert_Prefix.make ctxt;
  val timings = Comma_Proof_Profile.make_stage_totals "full_source_compact_zero" ["compact"];
  val compact = Comma_Proof_Profile.time_stage timings "compact" (fn () =>
    Comma_Proof_Profile.semantic_scope session "full-source-base" (SOME 0) NONE
      "base-row-compact" (fn _ => #compact issuer row));
  val _ = if Thm.term_of (Thm.lhs_of compact) aconv (@{term comma_sparse_compact} $ row) andalso
      null (Thm.hyps_of compact) andalso Thm.nprems_of compact = 0 andalso null (Thm.tpairs_of compact)
    then () else error "full class-zero compact changed its exact source";
  val output = HOLogic.dest_list (Thm.term_of (Thm.rhs_of compact));
  val _ = Output.physical_stderr ("full source compact class=0 output_cells=" ^ Int.toString (length output) ^
    " " ^ Comma_Proof_Profile.stage_profile_stats timings ^ " " ^ #stats issuer () ^ "\n");
  val (_,lthy') = Local_Theory.note ((Binding.name "comma_guarded_full_class_zero_compact_pilot",[]),
    [source,compact]) lthy;
in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_full_class_zero_compact_pilot};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full class-zero compact pilot"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "full class-zero compact pilot uses oracle or skipped proof";
\<close>
end
