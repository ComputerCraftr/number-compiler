theory Comma_Symbolic_B32_Edge_0_1_Probe
  imports Comma_Symbolic_B32_Base_Row_One_Pilot.Comma_Symbolic_B32_Base_Row_One_Pilot
    Comma_Symbolic_Sparse_Compact_Real_Candidate.Comma_Symbolic_Sparse_Compact_Real_Candidate
begin

text \<open>One exact class-zero Live edge into class one. The receiver table
contains only that actual successor row; other slots are empty scaffolding,
so this fixture does not claim a complete Level1 vector.\<close>

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val bundle = @{thms comma_sparse_compact_real_candidate};
  val _ = if length bundle = 2 then () else error "foreign class-zero compact bundle";
  val source_zero = hd bundle;
  val compact_zero = List.last bundle;
  val (left_zero,bad_zero) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of source_zero));
  val expected_zero = @{term comma_guarded_bad_rows} $ (@{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} 0);
  val _ = if left_zero aconv expected_zero andalso
    Thm.term_of (Thm.lhs_of compact_zero) aconv (@{term comma_sparse_compact} $ bad_zero)
    then () else error "foreign class-zero compaction source";
  val compacted_zero = Thm.term_of (Thm.rhs_of compact_zero);
  fun is_one cell = (case strip_comb (#2 (HOLogic.dest_prod cell)) of
      (Const (name,_),[child]) => name = @{const_name Comma_Guarded_Live} andalso
        child aconv HOLogic.mk_number @{typ nat} 1
    | _ => false);
  val cells = HOLogic.dest_list compacted_zero;
  val position = find_index is_one cells;
  val _ = if position >= 0 then () else error "checked compacted class-zero row has no Live 1 edge";
  val cell = nth cells position;
  val proposition = HOLogic.mk_Trueprop (HOLogic.mk_mem (cell,
    @{term "set :: comma_guarded_row \<Rightarrow> (nat \<times> comma_guarded_decade) set"} $ compacted_zero));
  val member = Goal.prove ctxt [] [] proposition (fn {context,...} =>
    EVERY (replicate position (resolve_tac context [@{thm list.set_intros(2)}] 1) @
      [resolve_tac context [@{thm list.set_intros(1)}] 1]));
  val source_one = @{thm comma_guarded_seed_one};
  val row_one = Comma_B32_Base_Row_Issuer.row_from_source 1 source_one;
  val compact_one = Comma_B32_Base_Row_Issuer.check row_one @{thm comma_guarded_b32_base_row_1};
  val target = Thm.term_of (Thm.rhs_of compact_one);
  val empty = @{term "[]::comma_guarded_row"};
  val receiver = HOLogic.mk_list @{typ comma_guarded_row} (empty :: target :: replicate 44 empty);
  val singleton = HOLogic.mk_list @{typ "nat \<times> comma_guarded_decade"} [cell];
  val session = "Comma_Symbolic_B32_Edge_0_1_Probe";
  val timings = Comma_Proof_Profile.make_stage_totals "b32_edge_0_1" ["join"];
  val joined = Comma_Proof_Profile.time_stage timings "join" (fn () =>
    Comma_Proof_Profile.semantic_scope session "sparse-dyadic" (SOME 0) NONE "receiver-row"
      (fn _ => #compact_join (Comma_Sparse_Levels.make ctxt session) 1 singleton receiver));
  val _ = Output.physical_stderr ("B32 edge 0->1 joined_cells=" ^
    Int.toString (length (HOLogic.dest_list (Thm.term_of (Thm.rhs_of joined)))) ^ " " ^
    Comma_Proof_Profile.stage_profile_stats timings ^ "\n");
  val checked = [source_zero,compact_zero,member,source_one,compact_one,joined];
  val (_,lthy') = Local_Theory.note ((Binding.name "comma_b32_edge_0_1_probe",[]),checked) lthy;
in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_b32_edge_0_1_probe};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Real B32 0-to-1 edge"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "real B32 edge uses oracle or skipped proof";
\<close>
end
