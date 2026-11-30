theory Comma_Symbolic_B32_Row_Checkpoint
  imports Comma_Symbolic_B32_Row_Square.Comma_Symbolic_B32_Row_Square
begin

text \<open>Independently issued row receipts compose into the ordinary exact
successor theorem. No checkpoint may replace a receiver or its predecessor.\<close>

lemma comma_sparse_level_from_checked_square:
  fixes width :: nat
  assumes "comma_sparse_levels k seeds = rows"
    "2^k = width"
    "comma_sparse_square width rows = next"
  shows "comma_sparse_levels (Suc k) seeds = next"
  using assms by (simp only: comma_sparse_levels.simps(2))

ML_file "row_checkpoint.ML"

ML \<open>
  val ctxt = @{context};
  val empty = @{term "[]::comma_guarded_row"};
  val first = @{term "[(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2)),(2,Comma_Guarded_Live 1)]::comma_guarded_row"};
  val second = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val seeds = HOLogic.mk_list @{typ comma_guarded_row} (first::second::replicate 44 empty);
  val previous = #base (Comma_Sparse_Levels.make_full ctxt "Comma_Symbolic_B32_Row_Checkpoint") seeds;
  val owner = Comma_Sparse_Row_Checkpoint.make ctxt "Comma_Symbolic_B32_Row_Checkpoint" true;
  val rows = map (#issue owner seeds 0 previous) (0 upto 45);
  val result = #assemble owner seeds 0 previous rows;
  val reference = #advance (Comma_Sparse_Row_Square.make ctxt "Comma_Symbolic_B32_Row_Checkpoint" true) seeds 0 previous;
  val _ = if Thm.term_of (Thm.lhs_of result) aconv Thm.term_of (Thm.lhs_of reference) andalso
      Thm.term_of (Thm.rhs_of result) aconv Thm.term_of (Thm.rhs_of reference) then ()
    else error "row checkpoint changed exact successor";
  val swapped = nth rows 1 :: hd rows :: drop 2 rows;
  val _ = (case Exn.capture (fn () => #assemble owner seeds 0 previous swapped) () of
      Exn.Exn (ERROR _) => () | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "row checkpoint accepted swapped classes");
  val checked = @{thms comma_sparse_level_from_checked_square comma_sparse_square_from_row_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Dyadic row checkpoint foundations"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles (result::reference::checked)) andalso
    not (Thm_Deps.has_skip_proof (result::reference::checked)) then ()
    else error "dyadic row checkpoint uses oracle or skipped proof";
\<close>
end
