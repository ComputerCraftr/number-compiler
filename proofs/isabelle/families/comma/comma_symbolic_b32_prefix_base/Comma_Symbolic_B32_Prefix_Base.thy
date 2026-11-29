theory Comma_Symbolic_B32_Prefix_Base
  imports Comma_Symbolic_Sparse_Insert_Prefix.Comma_Symbolic_Sparse_Insert_Prefix
begin

text \<open>Optional injection retains the same kernel equation and fail-closed
validation as the default compactor. Concrete callers opt in separately.\<close>

ML \<open>
structure Comma_Sparse_Prefix_Base =
struct
  fun make ctxt session allow_stops =
    let
      val engine = if allow_stops then Comma_Sparse_Levels.make_full ctxt session
        else Comma_Sparse_Levels.make ctxt session
      val issuer = Comma_Sparse_Insert_Prefix.make ctxt
    in {base= #base_with engine (#compact issuer), stats= #stats issuer} end
end
\<close>

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val empty = @{term "[]::comma_guarded_row"};
  val first = @{term "[(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2)),(2,Comma_Guarded_Live 1)]::comma_guarded_row"};
  val second = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine),(8,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val rows = HOLogic.mk_list @{typ comma_guarded_row} (first::second::replicate 44 empty);
  val baseline = #base (Comma_Sparse_Levels.make_full ctxt "Comma_Symbolic_B32_Prefix_Base") rows;
  val candidate = #base (Comma_Sparse_Prefix_Base.make ctxt "Comma_Symbolic_B32_Prefix_Base" true) rows;
  val _ = if Thm.term_of (Thm.lhs_of candidate) aconv Thm.term_of (Thm.lhs_of baseline) andalso
      Thm.term_of (Thm.rhs_of candidate) aconv Thm.term_of (Thm.rhs_of baseline) then ()
    else error "injected base changed checked result";
  val wrong = (fn row => Thm.reflexive (Thm.cterm_of ctxt row));
  val _ = (case Exn.capture (fn () => #base_with (Comma_Sparse_Levels.make_full ctxt
      "Comma_Symbolic_B32_Prefix_Base") wrong rows) () of
      Exn.Exn (ERROR _) => () | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "injected base accepted a foreign row theorem");
  val (_,lthy') = Local_Theory.note
    ((Binding.name "comma_b32_prefix_base_fixture",[]),[baseline,candidate]) lthy;
in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_b32_prefix_base_fixture};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "B32 prefix base fixture"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "injected base fixture uses oracle or skipped proof";
\<close>
end
