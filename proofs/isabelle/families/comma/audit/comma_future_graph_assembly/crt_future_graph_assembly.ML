(* An invocation fixes one checked graph's state set, live predicate, ordered
   children and row accessor. The callback returns kernel theorems, not rows
   asserted by an untrusted proposal. Both caches are invocation-scoped. *)
structure Comma_Future_Graph_Assembly =
struct
  fun make ctxt states live children {member, shape, status, dead_row} limit =
    let
      val _ = if limit > 0 then () else error "Future graph assembly needs a positive budget"
      val known = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
      val used = Unsynchronized.ref 0
      val dead = Comma_Future_Dead_Issuer.make ctxt
        (@{term "comma_future_ordered_children ::
          (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> nat list"} $ children) live dead_row limit
      fun nat n = if n >= 0 then HOLogic.mk_number @{typ nat} n
        else error "Future graph class must be a natural"
      fun same left right = Envir.beta_eta_contract left aconv Envir.beta_eta_contract right
      fun exact label expected fact =
        if Thm.nprems_of fact = 0 andalso null (Thm.hyps_of fact) andalso
          null (Thm.tpairs_of fact) andalso null (Term.add_frees (Thm.prop_of fact) []) andalso
          null (Term.add_vars (Thm.prop_of fact) []) andalso
          null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact]) andalso
          same (Thm.prop_of fact) (HOLogic.mk_Trueprop expected)
        then () else error ("Future graph " ^ label ^ " has a foreign or open theorem")
      fun issue key =
        (case Inttab.lookup (!known) key of SOME fact => fact | NONE =>
          let
            val q = nat key
            val _ = if !used < limit then used := !used + 1
              else error "Future graph row issuance exceeds its checked budget"
            val member_fact = member key
            val _ = exact "membership" (HOLogic.mk_mem (q,states)) member_fact
            val shape_fact = shape key
            val shape_term = @{term "comma_future_local_shape :: nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
              (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $ states $ live $ children $ q
            val _ = exact "shape" shape_term shape_fact
            val status_fact = status key
            val _ = if Thm.nprems_of status_fact = 0 andalso null (Thm.hyps_of status_fact) andalso
                null (Thm.tpairs_of status_fact) andalso null (Term.add_frees (Thm.prop_of status_fact) []) andalso
                null (Term.add_vars (Thm.prop_of status_fact) []) andalso
                null (Thm_Deps.all_oracles [status_fact]) andalso not (Thm_Deps.has_skip_proof [status_fact])
              then () else error "Future graph status theorem is not closed and kernel-checked"
            val current = live $ q
            val proposition = HOLogic.dest_Trueprop (Thm.prop_of status_fact)
            val fact = if same proposition current then
                @{thm comma_future_local_receipt_live} OF [shape_fact,status_fact]
              else if same proposition (HOLogic.mk_not current) then
                @{thm comma_future_local_receipt_dead} OF [shape_fact,#issue dead key]
              else error "Future graph status names a foreign state or predicate"
            val goal = @{term "comma_future_local_receipt :: nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
              (nat \<Rightarrow> nat option \<times> nat option) \<Rightarrow> nat \<Rightarrow> bool"} $ states $ live $ children $ q
            val _ = exact "receipt" goal fact
            val _ = known := Inttab.update_new (key,fact) (!known)
          in fact end)
    in {issue=issue,issued=fn () => !used,dead_issued= #issued dead} end
end
