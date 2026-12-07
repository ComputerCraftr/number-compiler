theory Comma_Return_Receipt_Smoke
  imports Comma_Source_Boundary_Receipt.Comma_Source_Boundary_Receipt
    Comma_Semantic_Branch_N3.Comma_Semantic_Branch_N3
begin

text \<open>Source-issued full outcomes are consumed directly, before any
legacy round evaluation. The independent trace-cache regression remains in
the selected-block smoke.\<close>

ML \<open>
  val _ =
    let
      val ctxt = Context.proof_map
        (fold (Named_Theorems.add_thm @{named_theorems comma_completed_boundary_semantics})
          @{thms comma_n3_source_semantics}) @{context}
      val engine = Comma_Source_Boundary_Receipts.make_engine ctxt
      fun check q expected =
        let val {finite_outcome,macro,...} = #boundary engine q
            val _ = if finite_outcome aconv expected then ()
              else error "Source boundary receipt returned a different ordered outcome"
            val _ = if null (Thm_Deps.all_oracles [macro]) then ()
              else error "Source boundary receipt used an oracle"
        in () end
      val _ = check @{term "(Comma_N,3,25)::comma_boundary_state"} @{term "Comma_Fork_At 5 0"}
      val _ = check @{term "(Comma_N,5,25)::comma_boundary_state"} @{term "Comma_Landmine_At 0"}
      val _ = check @{term "(Comma_Z,5,25)::comma_boundary_state"} @{term "Comma_Landmine_At 3"}
      val _ = if #boundary_work engine () = (3,0,0) then ()
        else error "Source boundary receipt replayed a round"
      fun reject theorem =
        let
          val malformed = Context.proof_map
            (Named_Theorems.add_thm @{named_theorems comma_completed_boundary_semantics} theorem)
            @{context}
          val rejected = ((Comma_Source_Boundary_Receipts.make_engine malformed; false)
            handle ERROR message => String.isPrefix "Imported comma boundary trace" message)
        in if rejected then () else error "Malformed semantic receipt was accepted" end
      val _ = reject @{thm TrueI}
      val _ = reject (Thm.trivial @{cprop True})
    in () end;
\<close>
ML \<open>
  val facts = @{thms comma_n3_source_semantics comma_source_boundary_receipt};
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Return receipt fixture depends on an oracle or skipped proof";
\<close>

end
