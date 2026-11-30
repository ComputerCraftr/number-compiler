(* Exact ordered coverage over authenticated literal child rows. *)
structure Comma_MDD_Coverage_Helper =
struct
  fun issue ctxt children child_results labels child_function =
    let
      val natT = @{typ nat}
      val nat = HOLogic.mk_number natT
      val label_terms = HOLogic.mk_list natT (map nat labels)
      fun number t = (case HOLogic.dest_number t of (typ,n) =>
        if typ = natT andalso n >= 0 then n else error "Invalid coverage class")
      fun dest_rows rows = map (fn entry => let val (cid,bits) = HOLogic.dest_prod entry
        in (number cid,bits) end) (HOLogic.dest_list rows)
              fun literal xs = HOLogic.mk_list natT (map nat xs)
              fun instantiate theorem bindings = Drule.infer_instantiate ctxt
                (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
              fun subseq [] ys = instantiate @{thm comma_mdd_ids_subseq.empty} [("ys",literal ys)]
                | subseq (xs as x::rest) (y::tail) =
                    if x = y then Thm.implies_elim
                      (instantiate @{thm comma_mdd_ids_subseq.matched}
                        [("x",nat x),("xs",literal rest),("ys",literal tail)]) (subseq rest tail)
                    else if x > y then Thm.implies_elim
                      (instantiate @{thm comma_mdd_ids_subseq.skip}
                        [("x",nat y),("xs",literal xs),("ys",literal tail)]) (subseq xs tail)
                    else error "MDD child class is absent from parent labels"
                | subseq _ [] = error "MDD child classes exceed parent labels"
              val member = @{term "(\<in>) :: nat \<Rightarrow> nat set \<Rightarrow> bool"}
              val row_set = @{term "set :: (nat \<times> nat) list \<Rightarrow> (nat \<times> nat) set"}
              val nat_set = @{term "set :: nat list \<Rightarrow> nat set"}
              val image = @{term "image :: (nat \<times> nat \<Rightarrow> nat) \<Rightarrow> (nat \<times> nat) set \<Rightarrow> nat set"}
              val first = @{term "fst :: nat \<times> nat \<Rightarrow> nat"}
              val predicate = Abs ("child",natT, HOLogic.mk_all ("cid",natT,
                HOLogic.mk_imp (member $ Bound 0 $ (image $ first $ (row_set $ (child_function $ Bound 1))),
                  member $ Bound 0 $ (nat_set $ label_terms))))
              val lookup_context = Comma_Entry_Arithmetic.natural_context ctxt |>
                Simplifier.add_simps @{thms comma_mdd_child_rows_lookup.simps list.map fst_conv}
              fun certify (child_id,(child_rows,_)) =
                let
                  val ids = map fst (dest_rows child_rows)
                  val ordered = subseq ids labels
                  val map_request = @{term "map :: (nat \<times> nat \<Rightarrow> nat) \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list"} $ first $ child_rows
                  val map_eq = Simplifier.rewrite lookup_context (Thm.cterm_of ctxt map_request)
                  val _ = if Thm.term_of (Thm.rhs_of map_eq) aconv literal ids then ()
                    else error "MDD child label extraction changed its rows"
                  val row_rule = instantiate @{thm comma_mdd_row_ids_covered}
                    [("rows",child_rows),("labels",label_terms)]
                  val transported = Conv.fconv_rule
                    (Conv.prems_conv 1 (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
                      Simplifier.add_simp map_eq))) row_rule
                  val covered = Thm.implies_elim transported ordered
                  val lookup_eq = Simplifier.rewrite lookup_context
                    (Thm.cterm_of ctxt (child_function $ nat child_id))
                  val _ = if Thm.term_of (Thm.rhs_of lookup_eq) aconv child_rows then ()
                    else error "MDD child coverage lookup changed its rows"
                  val prop = HOLogic.mk_Trueprop (Envir.beta_norm (predicate $ nat child_id))
                  val result = Goal.prove ctxt [] [] prop (fn _ =>
                    simp_tac (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp lookup_eq) 1 THEN
                    resolve_tac ctxt [covered] 1)
                in Comma_CRT_MDD_Proof_Utils.exact_prop ctxt "MDD child coverage" prop result end
              val facts = map (fn item as (child_id,_) => (child_id,certify item)) child_results
              fun fact child_id = (case AList.lookup (op =) facts child_id of
                SOME theorem => theorem | NONE => error "MDD child coverage receipt missing")
              val all_children = Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "MDD ordered child coverage"
                predicate (map nat children) (map fact children)
    in all_children end
end
