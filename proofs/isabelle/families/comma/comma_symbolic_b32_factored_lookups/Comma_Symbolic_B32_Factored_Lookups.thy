theory Comma_Symbolic_B32_Factored_Lookups
  imports Comma_Symbolic_B32_Factored_Vector.Comma_Symbolic_B32_Factored_Vector
begin

local_setup \<open>fn lthy =>
let
  val ctxt = Local_Theory.target_of lthy;
  val raw_definition = @{thm comma_b32_level0_receiver_vector_def};
  val definition = (case Thm.prop_of raw_definition of
    Const (@{const_name Pure.eq},_) $ _ $ _ => raw_definition
  | _ => mk_meta_eq raw_definition);
  val literal = Thm.term_of (Thm.rhs_of definition);
  val rows = HOLogic.dest_list literal;
  val source = HOLogic.dest_list (nth rows 2);
  fun child_of cell = let val (_,out) = HOLogic.dest_prod cell
    in case strip_comb out of (Const (name,_),[child]) =>
      if name = @{const_name Comma_Guarded_Live} then SOME child else NONE | _ => NONE end;
  val children = Termtab.dest (fold (fn t => Termtab.update (t,()))
    (map_filter child_of source) Termtab.empty) |> map fst;
  val issuer = Comma_B32_Raw_Join_Cells.make_shared ctxt "Comma_Symbolic_B32_Factored_Lookups";
  val receiver = @{term comma_sparse_receive} $ literal;
  val lookup_facts = map (#receiver_fact issuer 2 receiver) children;
  fun convert fact =
    let val lhs = Thm.term_of (Thm.lhs_of fact)
        val child = (case strip_comb lhs of (head,[rows,child]) =>
          if head aconv @{term comma_sparse_receive} andalso rows aconv literal
          then child else error "foreign literal lookup"
          | _ => error "malformed literal lookup")
    in Comma_Receiver_Factor.lookup ctxt definition child fact end;
  val begun = Time.now ();
  val results = map convert lookup_facts;
  val _ = Comma_Proof_Profile.report ("factored row2 lookups=" ^ Int.toString (length results) ^
    " issue_seconds=" ^ Time.toString (Time.- (Time.now (), begun)));
  val begun_note = Time.now ();
  val (_,next) = Local_Theory.note ((Binding.name "comma_guarded_b32_factored_row2_lookups",[]),results) lthy;
  val _ = Comma_Proof_Profile.report ("factored lookup note_seconds=" ^ Time.toString (Time.- (Time.now (), begun_note)));
in next end
\<close>

ML \<open>
  val checked = @{thms comma_guarded_b32_factored_row2_lookups};
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Factored_Lookups"
    "sparse-ledger" "lookup-audit" NONE "lookup-dependency-audit" (SOME 2) "start";
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Actual factored row2 lookups"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = Comma_Proof_Profile.progress_event "Comma_Symbolic_B32_Factored_Lookups"
    "sparse-ledger" "lookup-audit" NONE "lookup-dependency-audit" (SOME 2) "done";
\<close>
end
