(* Transfer exact requests across a conservative receiver-vector definition. *)
structure Comma_Receiver_Factor =
struct
  fun checked label fact =
    if null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso
      null (Thm.tpairs_of fact) then fact else error (label ^ " is conditional")
  fun parts ctxt definition =
    let
      val fact = checked "receiver definition" (Thm.transfer (Proof_Context.theory_of ctxt) definition)
      val named = Thm.term_of (Thm.lhs_of fact)
      val literal = Thm.term_of (Thm.rhs_of fact)
      val _ = if null (Term.add_frees named []) andalso null (Term.add_vars named []) andalso
        null (Term.add_frees literal []) andalso null (Term.add_vars literal [])
        then () else error "receiver vector definition is open"
      val _ = ignore (HOLogic.dest_list literal)
    in (fact,named,literal) end
  fun lookup ctxt definition child literal_fact =
    let
      val (def,named,literal) = parts ctxt definition
      val receive = @{term comma_sparse_receive}
      val source = Thm.combination
        (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt receive)) def)
        (Thm.reflexive (Thm.cterm_of ctxt child))
      val fact = checked "literal receiver" literal_fact
      val _ = if Thm.term_of (Thm.lhs_of fact) aconv (receive $ literal $ child)
        then () else error "literal receiver request mismatch"
      val result = Thm.transitive source fact
      val _ = if Thm.term_of (Thm.lhs_of result) aconv (receive $ named $ child)
        then () else error "factored receiver request mismatch"
    in result end
  fun row_request ctxt definition span left =
    let
      val (def,_,_) = parts ctxt definition
      val refl = Thm.reflexive o Thm.cterm_of ctxt
      val receive = Thm.combination (refl @{term comma_sparse_receive}) def
      val join = Thm.combination
        (Thm.combination (Thm.combination (refl @{term comma_guarded_decade_join}) (refl span)) (refl left)) receive
    in Thm.combination (refl @{term comma_sparse_compact}) join end
  fun to_named ctxt definition span left literal_fact =
    let val bridge = row_request ctxt definition span left
        val _ = checked "literal row" literal_fact
        val _ = if Thm.term_of (Thm.lhs_of literal_fact) aconv Thm.term_of (Thm.rhs_of bridge)
          then () else error "literal row request mismatch"
    in Thm.transitive bridge literal_fact end
  fun to_literal ctxt definition span left named_fact =
    let val bridge = row_request ctxt definition span left
        val _ = checked "named row" named_fact
        val _ = if Thm.term_of (Thm.lhs_of named_fact) aconv Thm.term_of (Thm.lhs_of bridge)
          then () else error "named row request mismatch"
    in Thm.transitive (Thm.symmetric bridge) named_fact end
end
