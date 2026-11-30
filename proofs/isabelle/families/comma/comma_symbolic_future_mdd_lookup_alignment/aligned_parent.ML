(* Feed exact aligned operand equations into the existing parent converter. *)
structure Comma_MDD_Aligned_Parent =
struct
  fun issue ctxt {period,children,labels,child_rows} =
    let
      val natT = @{typ nat}
      val rowT = HOLogic.mk_prodT (natT,natT)
      val childT = HOLogic.mk_prodT (natT,HOLogic.listT rowT)
      fun nat n = HOLogic.mk_number natT n
      fun rows_term rows = HOLogic.mk_list rowT
        (map (fn (cid,bits) => HOLogic.mk_prod (nat cid,bits)) rows)
      val child_table = HOLogic.mk_list childT
        (map (fn (id,rows) => HOLogic.mk_prod (nat id,rows_term rows)) child_rows)
      val labels_term = HOLogic.mk_list natT (map nat labels)
      val sorted = Comma_MDD_Lookup_Alignment.sorted ctxt labels_term
      val selection_context = Comma_Entry_Arithmetic.natural_context ctxt |>
        Simplifier.add_simps @{thms comma_mdd_child_rows_lookup.simps}
      fun child (id,rows) =
        let
          val row = rows_term rows
          val request = @{term comma_mdd_child_rows_lookup} $ child_table $ nat id
          val selection = Simplifier.rewrite selection_context (Thm.cterm_of ctxt request)
          val _ = if Thm.term_of (Thm.rhs_of selection) aconv row then ()
            else error "Aligned parent child selection changed its requested row"
          val vector = Comma_MDD_Lookup_Alignment.issue_sorted ctxt sorted row labels_term
          val operands = Comma_MDD_Lookup_Alignment.project ctxt row labels_term vector
        in selection :: operands end
      val equations = maps child child_rows
      val issuer = Comma_MDD_Sparse_Parent_Issuer.make_with ctxt equations
    in #issue issuer {period=period,children=children,labels=labels,child_rows=child_rows} end
end
