theory Comma_Symbolic_Sparse_Compact_Real_Candidate
  imports Comma_Symbolic_B32_Row.Comma_Symbolic_B32_Row
    Comma_Symbolic_Sparse_Insert_Prefix.Comma_Symbolic_Sparse_Insert_Prefix
begin

text \<open>Measure the optional checked compact issuer independently on the
published class-zero bad source row. No B32 closure is asserted.\<close>

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val source = @{thm comma_guarded_class_zero_bad_row};
  val (left,row) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of source));
  val expected = @{term comma_guarded_bad_rows} $ (@{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} 0);
  val _ = if left aconv expected andalso null (Thm.hyps_of source) andalso
    Thm.nprems_of source = 0 andalso null (Thm.tpairs_of source) then ()
    else error "candidate benchmark did not select exact checked class-zero row";
  val _ = Output.physical_stderr ("sparse compact candidate class=0 input_cells=" ^
    Int.toString (length (HOLogic.dest_list row)) ^ "\n");
  val session = "Comma_Symbolic_Sparse_Compact_Real_Candidate";
  val issuer = Comma_Sparse_Insert_Prefix.make ctxt;
  val timings = Comma_Proof_Profile.make_stage_totals "sparse_compact_candidate" ["candidate"];
  val candidate = Comma_Proof_Profile.time_stage timings "candidate" (fn () =>
    Comma_Proof_Profile.semantic_scope session "sparse-base-benchmark" (SOME 0) NONE
      "row-prefix" (fn _ => #compact issuer row));
  val _ = if Thm.term_of (Thm.lhs_of candidate) aconv (@{term comma_sparse_compact} $ row) andalso
    null (Thm.hyps_of candidate) andalso Thm.nprems_of candidate = 0 andalso
    null (Thm.tpairs_of candidate) then () else error "candidate compact changed exact source request";
  val output = HOLogic.dest_list (Thm.term_of (Thm.rhs_of candidate));
  val _ = Output.physical_stderr ("sparse compact candidate class=0 output_cells=" ^
    Int.toString (length output) ^ " " ^ Comma_Proof_Profile.stage_profile_stats timings ^ " " ^
    #stats issuer () ^ "\n");
  val (_,lthy') = Local_Theory.note ((Binding.name "comma_sparse_compact_real_candidate",[]),[source,candidate]) lthy;
in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_sparse_compact_real_candidate};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact class-zero compact candidate"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "class-zero compact candidate uses oracle or skipped proof";
\<close>
end
