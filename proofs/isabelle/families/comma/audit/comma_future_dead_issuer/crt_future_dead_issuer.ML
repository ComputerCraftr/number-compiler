(* Consume exact, already-checked child and dead predicates. A visited set is
   only a local cycle refusal, never exported as a rank or action coordinate. *)
structure Comma_Future_Dead_Issuer =
struct
  fun make ctxt children live lookup limit =
    let
      val _ = if limit > 0 then () else error "Dead-class issuance needs a positive budget"
      val known = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
      val used = Unsynchronized.ref 0
      fun nat n = HOLogic.mk_number @{typ nat} n
      fun number value =
        (case try HOLogic.dest_number value of
          SOME (T,n) => if T = @{typ nat} andalso n >= 0 andalso value aconv nat n then n
            else error "Dead-class child is not a canonical natural"
        | NONE => error "Dead-class child is not a numeral")
      fun closed fact =
        if Thm.nprems_of fact = 0 andalso null (Thm.hyps_of fact) andalso
            null (Term.add_frees (Thm.prop_of fact) []) andalso
            null (Term.add_vars (Thm.prop_of fact) []) andalso
            null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
        then () else error "Dead-class row is not a closed checked fact"
      fun same_term left right =
        Envir.beta_eta_contract left aconv Envir.beta_eta_contract right
      fun row key =
        let
          val {children=child_fact,dead=dead_fact} = lookup key
          val _ = (closed child_fact; closed dead_fact)
          val (left,right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of child_fact))
          val _ = if same_term left (children $ nat key) then ()
            else error "Dead-class children fact names a foreign source"
          val dead_goal = HOLogic.mk_not (live $ nat key)
          val _ = if same_term (HOLogic.dest_Trueprop (Thm.prop_of dead_fact)) dead_goal then ()
            else error "Dead-class fact names a live or foreign source"
          val targets = map number (HOLogic.dest_list right)
          val _ = if length targets <= 2 then () else error "Dead-class row has extra slots"
        in (child_fact,targets) end
      fun prove key child_fact targets descendants =
        let
          val goal = HOLogic.mk_Trueprop
            (@{term "comma_all_branches_terminate :: (nat \<Rightarrow> nat list) \<Rightarrow> nat \<Rightarrow> bool"} $
              children $ nat key)
          val (rule, bindings) = (case targets of
              [] => (@{thm comma_dead_issuer_zero}, [])
            | [left] => (@{thm comma_dead_issuer_one}, [("left", nat left)])
            | [left,right] => (@{thm comma_dead_issuer_two},
                [("left", nat left), ("right", nat right)])
            | _ => error "Dead-class row has extra slots")
          val instantiations = ("children",children) :: ("q",nat key) :: bindings
          val instance = Drule.infer_instantiate ctxt
            (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) instantiations) rule
          val theorem = instance OF (child_fact :: descendants)
          val _ = if same_term (Thm.prop_of theorem) goal then ()
            else error "Dead-class conclusion names a foreign source"
        in theorem end
      fun issue root =
        let
          val pending = Unsynchronized.ref [(root,false)]
          val active = Unsynchronized.ref Intset.empty
          val rows = Unsynchronized.ref (Inttab.empty: (thm * int list) Inttab.table)
          fun advance () = (case !pending of
              [] => ()
            | (key,ready)::rest =>
              let val _ = pending := rest in
                if Inttab.defined (!known) key then ()
                else if ready then
                  let
                    val (fact,children_ids) = the (Inttab.lookup (!rows) key)
                    val descendants = map (fn child =>
                      (case Inttab.lookup (!known) child of SOME th => th
                        | NONE => error "Dead-class child proof is missing")) children_ids
                    val theorem = prove key fact children_ids descendants
                    val _ = known := Inttab.update_new (key,theorem) (!known)
                    val _ = active := Intset.remove key (!active)
                  in () end
                else
                  let
                    val _ = if Intset.member (!active) key then error "Dead-class graph contains a cycle" else ()
                    val _ = if !used < limit then used := !used + 1
                      else error "Dead-class issuance exceeds its checked budget"
                    val (fact,children_ids) = row key
                    val _ = rows := Inttab.update_new (key,(fact,children_ids)) (!rows)
                    val _ = active := Intset.insert key (!active)
                    val _ = pending := map (fn child => (child,false)) children_ids @
                      (key,true) :: !pending
                  in () end
              end)
          val _ = while not (null (!pending)) do advance ()
          val theorem = (case Inttab.lookup (!known) root of SOME th => th
            | NONE => error "Dead-class root was not issued")
          val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
            "Compositional dead-class termination" [theorem]
        in theorem end
    in {issue=issue,issued=fn () => !used} end
end
