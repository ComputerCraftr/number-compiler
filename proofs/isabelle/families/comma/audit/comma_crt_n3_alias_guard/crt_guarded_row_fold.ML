(* Replay the current selector's decision graph with a fixed receiving
   reader. Guard coordinates restrict each edge without becoming row keys. *)
structure Comma_CRT_Guarded_Row_Fold =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Compare = Comma_CRT_Summary_Compare
  structure Proofs = Table (type key = int * int list
    val ord = prod_ord int_ord (list_ord int_ord))

  fun make ctxt graph limit property issue_leaf =
    let
      val memo = Unsynchronized.ref Proofs.empty
      val issued = Unsynchronized.ref 0
      val reused = Unsynchronized.ref 0
      val edges = Cofactor.make_edges ctxt graph
      fun certify box id =
        (case Proofs.lookup (!memo) (id,box) of
          SOME proof => (reused := !reused + 1; proof)
        | NONE =>
            let
              val _ = if !issued < limit then issued := !issued+1
                else error "Guarded class row scope exceeded its node budget"
              val current = get graph id
              val _ = if #kind current = Selector then () else error "Foreign guarded class selector"
              val prop = property (Thm.term_of (#read current))
              fun here tactic = Compare.prove_here ctxt box prop tactic
              val proof = (case #shape current of
                Literal label =>
                  let val leaf = issue_leaf box (snd (HOLogic.dest_number label)) current
                  in here (fn {context,prems} =>
                    SOLVED' (resolve_tac context [leaf OF prems]) 1) end
              | Decision (axis,links) =>
                  let
                    val lane = nth box axis
                    fun part (mask,child) =
                      let val active = Compare.overlap lane mask in
                      if active = 0 then NONE
                      else
                        let
                          val region = Compare.select box axis active
                          val fact = certify region child
                          val edge = #selected edges region id child
                          val (head,args) = Term.strip_comb (Envir.beta_norm (prop $ Compare.clock))
                          val bindings = (case (head,args) of
                              (Const (name,_),[rows,selector,receiving,output,kind,digit,c]) =>
                                if name = @{const_name comma_crt_guarded_row_receipt}
                                then [("rows",rows),("selector",selector),("receiving",receiving),
                                  ("output",output),("kind",kind),("digit",digit),("c",c),
                                  ("replacement",Thm.term_of (#read (get graph child)))]
                                else error "CRT row fold requires its checked receipt predicate"
                            | _ => error "CRT row fold has a malformed receipt predicate")
                          val transport = Drule.infer_instantiate ctxt
                            (map (fn (key,value) => ((key,0),Thm.cterm_of ctxt value)) bindings)
                            @{thm comma_crt_guarded_row_replace_selector}
                          val lifted = Compare.prove_here ctxt region prop (fn {context,prems} =>
                            resolve_tac context [transport OF [edge OF prems,fact OF prems]] 1)
                        in SOME (active,lifted) end
                      end
                    val children = map_filter part links
                  in
                    (case children of
                      [(mask,fact)] => if mask = lane then fact else error "Incomplete guarded class row lane"
                    | [] => error "Empty guarded class row cofactor"
                    | _ => Cofactor.join ctxt box axis children prop)
                  end)
              val _ = memo := Proofs.update_new ((id,box),proof) (!memo)
            in proof end)
      fun run box root =
        let val _ = Cofactor.guard box
            val proof = certify box root
        in {proof=proof,issued= !issued,reused= !reused} end
    in run end
end
