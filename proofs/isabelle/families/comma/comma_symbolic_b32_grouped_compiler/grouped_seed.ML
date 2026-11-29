structure Comma_Grouped_Seed =
struct
  (* Closed source-step theorems live in the compiler heap. Descendant
     sessions may reuse only exact request-keyed kernel receipts. *)
  val shared_extract = Comma_Source_Frontier_Extract.make @{context}
  fun issue session requested_classes lthy =
  let
  fun issue_class cid current =
  Comma_Proof_Profile.semantic_scope session
    "source-row" (SOME cid) NONE "guarded-row" (fn parent =>
  let
    val ctxt = Local_Theory.target_of current
    val atom = nth @{thms comma_guarded_bad_atom_programs} cid
    val (source,target) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of atom))
    val expected = @{term comma_guarded_bad_rows} $ (@{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} cid)
    val _ = if source aconv expected then () else error "source atom has wrong class"
    val (head,args) = strip_comb target
    val (program,shift,support) = (case args of [p,s,g] => (p,s,g)
      | _ => error "guarded atom did not bind a round request")
    val _ = if head = @{term comma_guarded_bad_round_rows} andalso
      support aconv @{term "mask 924 :: nat"} then () else error "foreign source atom"
    val guards = Comma_Sector_Guards.make ctxt {max_nodes=8192}
    val full_eq = Thm.transitive (Thm.symmetric (mk_meta_eq @{thm comma_guard_full_phase}))
      (#guard guards 1 0 0)
    val full = Thm.term_of (Thm.rhs_of full_eq)
    val builder = Comma_Grouped_Source_Row.make session ctxt cid parent shared_extract
    val relation = #issue builder program shift full
    val atom_numeric = Conv.fconv_rule
      (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp full_eq)) atom
    val seed = @{thm comma_source_phase_sym} OF [relation]
    val seed' = Conv.fconv_rule
      (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
        Simplifier.add_simp (Thm.symmetric (atom_numeric RS @{thm eq_reflection})))) seed
    val (seed_head,seed_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of seed'))
    val (rows,seed_source) = (case seed_args of [r,s] => (r,s)
      | _ => error "grouped seed has foreign shape")
    val _ = if seed_head = @{term comma_guarded_phase_equiv} andalso seed_source aconv expected
      then () else error "grouped seed changed source"
    val count = length (HOLogic.dest_list rows)
    val _ = Output.physical_stderr ("B32 grouped class=" ^ Int.toString cid ^ " row_entries=" ^ Int.toString count ^
      " " ^ #counts builder () ^ "\n")
    val (_,lthy') = Local_Theory.note ((Binding.name ("comma_guarded_grouped_seed_" ^ Int.toString cid),[]),[seed']) current
  in lthy' end)
  in fold issue_class requested_classes lthy end
end
