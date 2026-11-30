theory Comma_Symbolic_B32_Raw_Join_Row1_Pilot
  imports Comma_Symbolic_B32_Raw_Join_Row0_Pilot.Comma_Symbolic_B32_Raw_Join_Row0_Pilot
    Comma_Symbolic_B32_Raw_Join_Cells.Comma_Symbolic_B32_Raw_Join_Cells
begin

text \<open>This pilot compiles exactly the second row of the actual checked
Level 0 vector against all 46 of its actual receiver rows. It does not claim
a complete Level 1 vector.\<close>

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
  val left = nth rows 1;
  val metrics = nth (Comma_Sparse_Row_Profile.inspect 1 receiver) 1;
  val _ = Comma_Proof_Profile.report ("B32 Level1 class=1 input_cells=" ^ Int.toString (#cells metrics) ^
    " live=" ^ Int.toString (#lives metrics) ^ " candidate_intersections=" ^ Int.toString (#pairs metrics) ^
    " nonzero_intersections=" ^ Int.toString (#nonzero metrics));
  val timings = Comma_Proof_Profile.make_stage_totals "b32_level1_row1" ["join", "receipt"];
  val session = "Comma_Symbolic_B32_Raw_Join_Row1_Pilot";
  val joined = Comma_Proof_Profile.time_stage timings "join" (fn () =>
    Comma_Proof_Profile.semantic_scope session "sparse-dyadic" (SOME 1) NONE "receiver-row"
      (fn _ => #issue (Comma_B32_Raw_Join_Cells.make ctxt session 1) 1 left receiver));
  val expected = @{term comma_sparse_compact} $
    (@{term comma_guarded_decade_join} $ HOLogic.mk_number @{typ nat} 1 $ left $
      (@{term comma_sparse_receive} $ receiver));
  val _ = if Thm.term_of (Thm.lhs_of joined) aconv expected andalso null (Thm.hyps_of joined) andalso
      Thm.nprems_of joined = 0 andalso null (Thm.tpairs_of joined) then ()
    else error "Level1 row-one join changed exact request";
  val result = Comma_Proof_Profile.time_stage timings "receipt" (fn () => joined RS @{thm meta_eq_to_obj_eq});
  val _ = Output.physical_stderr ("B32 Level1 class=1 output_cells=" ^
    Int.toString (length (HOLogic.dest_list (Thm.term_of (Thm.rhs_of joined)))) ^ " " ^
    Comma_Proof_Profile.stage_profile_stats timings ^ "\n");
  val (_,lthy') = Local_Theory.note ((Binding.name "comma_guarded_b32_raw_join_row1_pilot",[]),[result]) lthy;
in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_raw_join_row1_pilot};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual B32 Level1 row-one pilot"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Level1 row-one pilot uses oracle or skipped proof";
\<close>
end
