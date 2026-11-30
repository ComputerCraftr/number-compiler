theory Comma_Symbolic_B32_Receiver_Factor
  imports Comma_Symbolic_B32_Raw_Join_Cells.Comma_Symbolic_B32_Raw_Join_Cells
begin

ML_file "receiver_factor.ML"

definition comma_receiver_factor_fixture :: "comma_guarded_row list" where
  "comma_receiver_factor_fixture =
    [[(1,Comma_Guarded_Live 1)], [(2,Comma_Guarded_Invalid)]]"

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val definition = mk_meta_eq @{thm comma_receiver_factor_fixture_def};
  val literal = Thm.term_of (Thm.rhs_of definition);
  val issuer = Comma_B32_Raw_Join_Cells.make_shared ctxt "Comma_Symbolic_B32_Receiver_Factor";
  val child = @{term "1::nat"};
  val receive = @{term comma_sparse_receive} $ literal;
  val literal_lookup = #receiver_fact issuer 0 receive child;
  val named_lookup = Comma_Receiver_Factor.lookup ctxt definition child literal_lookup;
  val left = @{term "[(1,Comma_Guarded_Live 1)]::comma_guarded_row"};
  val span = @{term "1::nat"};
  (* The production issuer requires 46 receiving rows; use a small closed
     arithmetic proof to exercise precisely the boundary transport itself. *)
  val request = @{term comma_sparse_compact} $
    (@{term comma_guarded_decade_join} $ span $ left $ receive);
  val literal_row = Simplifier.rewrite
    (Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
      @{thms comma_sparse_compact_def comma_sparse_insert.simps comma_sparse_receive_def
        comma_sparse_receiver_nil comma_sparse_receiver_cons comma_sparse_join_nil
        comma_sparse_join_live comma_sparse_join_invalid comma_sparse_full_join_stop
        comma_guard_lift_stop.simps comma_rotate_phase_def list.map list.size append.simps
        foldr_Nil foldr_Cons nth_Cons' nth_Cons_0}) (Thm.cterm_of ctxt request);
  val named_row = Comma_Receiver_Factor.to_named ctxt definition span left literal_row;
  val restored = Comma_Receiver_Factor.to_literal ctxt definition span left named_row;
  val _ = if Thm.prop_of restored aconv Thm.prop_of literal_row then ()
    else error "receiver definition changed original row equation";
  val _ = (case Exn.capture (fn () => Comma_Receiver_Factor.lookup ctxt definition @{term "0::nat"} literal_lookup) () of
    Exn.Exn (ERROR "literal receiver request mismatch") => ()
  | Exn.Exn exn => Exn.reraise exn | Exn.Res _ => error "foreign receiver lookup accepted");
  val (_,lthy') = Local_Theory.note ((Binding.name "comma_receiver_factor_fixture_receipts",[]),
    map (fn fact => fact RS @{thm meta_eq_to_obj_eq}) [named_lookup,named_row,restored]) lthy;
in lthy' end
\<close>

ML \<open>
  val checked = @{thms comma_receiver_factor_fixture_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Exact receiver factoring fixture"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
