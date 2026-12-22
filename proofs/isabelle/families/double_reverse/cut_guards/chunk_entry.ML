structure Chunk_Entry =
struct
fun run_from seed start pairs prefix checkpoints prior lthy =
  let
    val _ = if start < pairs then () else error "Checkpoint must precede target"
    fun reverse3 b = (b mod 10) * 100 + ((b div 10) mod 10) * 10 + b div 100
    val ctxt = Local_Theory.target_of lthy
    val natT = @{typ nat}
    val numerals = Unsynchronized.ref (Inttab.empty: term Inttab.table)
    fun numeral n = (case Inttab.lookup (!numerals) n of SOME t => t | NONE =>
      let val t = HOLogic.mk_number natT n
          val _ = numerals := Inttab.update (n, t) (!numerals)
      in t end)
    fun list xs = HOLogic.mk_list natT (map numeral xs)
    fun eq a b = HOLogic.mk_Trueprop (HOLogic.mk_eq (a, b))
    fun certify p rules = Goal.prove ctxt [] [] p
      (fn {context, ...} => simp_tac (fold Simplifier.add_simp rules context) 1)
    fun instantiate rule conclusion =
      Thm.instantiate (Thm.match (Thm.cterm_of ctxt (Thm.concl_of rule),
        Thm.cterm_of ctxt conclusion)) rule
    fun apply_rule rule conclusion premises =
      fold (fn fact => fn th =>
        let val (premise, _) = Logic.dest_implies (Thm.prop_of th)
            val matched = Thm.instantiate (Thm.match (Thm.cterm_of ctxt premise,
              Thm.cprop_of fact)) th
        in Thm.implies_elim matched fact end) premises (instantiate rule conclusion)
    val arithmetic = Unsynchronized.ref (Inttab.empty: (thm * thm) Inttab.table)
    val arithmetic_e = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
    fun m_facts b c =
      let val key = 2*b+c in
        (case Inttab.lookup (!arithmetic) key of SOME facts => facts | NONE =>
          let val total = 2*b+c
              val t = HOLogic.mk_binop @{const_name plus}
                (HOLogic.mk_binop @{const_name times} (numeral 2, numeral b), numeral c)
              val dv = HOLogic.mk_binop @{const_name divide} (t, numeral 1000)
              val md = HOLogic.mk_binop @{const_name modulo} (t, numeral 1000)
              val facts = (certify (eq dv (numeral (total div 1000))) [],
                           certify (eq md (numeral (total mod 1000))) [])
              val _ = arithmetic := Inttab.update (key, facts) (!arithmetic)
          in facts end) end
    fun e_fact b c =
      let val key = 2*b+c in
        (case Inttab.lookup (!arithmetic_e) key of SOME fact => fact | NONE =>
          let val total = 2 * reverse3 b + c
              val v = reverse3 (total mod 1000)
              val term = @{term e_step3} $ numeral c $ numeral b
              val rhs = HOLogic.mk_prod (numeral v, numeral (total div 1000))
              val fact = certify (eq term rhs) @{thms e_step3_def decimal_reverse_block3_def Let_def}
              val _ = arithmetic_e := Inttab.update (key, fact) (!arithmetic_e)
          in fact end) end
    val m_rules = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
    val e_rules = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
    fun consume th fact =
      let val (premise, _) = Logic.dest_implies (Thm.prop_of th)
          val matched = Thm.instantiate (Thm.match (Thm.cterm_of ctxt premise,
            Thm.cprop_of fact)) th
      in Thm.implies_elim matched fact end
    fun specialized is_e b c =
      let val key = 2*b+c
          val cache = if is_e then e_rules else m_rules
      in case Inttab.lookup (!cache) key of SOME th => th | NONE =>
        let val th = if is_e then consume @{thm e_rev3_cons_step} (e_fact b c)
              else let val (dv, md) = m_facts b c
                   in consume (consume @{thm m_rev3_cons_step} dv) md end
            val _ = cache := Inttab.update (key, th) (!cache)
        in th end end
    val natlistT = HOLogic.listT natT
    val ccons = Thm.cterm_of ctxt (HOLogic.cons_const natT)
    val cnil = Thm.cterm_of ctxt (HOLogic.mk_list natT [])
    val cnumerals = Unsynchronized.ref (Inttab.empty: cterm Inttab.table)
    fun cnum n = (case Inttab.lookup (!cnumerals) n of SOME t => t | NONE =>
      let val t = Thm.cterm_of ctxt (numeral n)
          val _ = cnumerals := Inttab.update (n, t) (!cnumerals)
      in t end)
    fun ccons_num n xs = Thm.apply (Thm.apply ccons (cnum n)) xs
    fun clist xs = fold_rev ccons_num xs cnil
    fun instantiate_lists rule bindings =
      Thm.instantiate (TVars.empty, Vars.make
        (map (fn (name, value) => (((name, 0), natlistT), value)) bindings)) rule
    fun row is_e blocks =
      let
        fun advance_row [] suffix carry acc acc_term =
              let val final = if carry = 0 then acc else (if is_e then 100 else 1) :: acc
                  val final_term = if carry = 0 then acc_term
                    else ccons_num (if is_e then 100 else 1) acc_term
                  val base_rule = if is_e then (if carry = 0 then @{thm e_rev3_nil0} else @{thm e_rev3_nil1})
                    else (if carry = 0 then @{thm m_rev3_nil0} else @{thm m_rev3_nil1})
              in (final, final_term, instantiate_lists base_rule [("acc", acc_term)]) end
          | advance_row (b :: bs) suffix carry acc acc_term =
              let val total = 2 * (if is_e then reverse3 b else b) + carry
                  val next = total div 1000
                  val digit = if is_e then reverse3 (total mod 1000) else total mod 1000
                  val tail_term = Thm.dest_arg suffix
                  val (final, final_term, tail) = advance_row bs tail_term next (digit :: acc) (ccons_num digit acc_term)
                  val rule = instantiate_lists (specialized is_e b carry)
                    [("bs", tail_term), ("acc", acc_term), ("res", final_term)]
              in (final, final_term, Thm.implies_elim rule tail) end
        val (final, _, th) = advance_row blocks (clist blocks) 0 [] cnil
      in (final, th) end
    fun prove k blocks previous mth eth =
      let val prop = eq (@{term chunk_pairs} $ list seed $ numeral k) (list blocks)
          val sn = certify (eq (numeral k) (@{term Suc} $ numeral (k-1))) []
      in apply_rule @{thm chunk_link} prop [previous, mth, eth, sn] end
    val half_step = Unsynchronized.ref (NONE: thm option)
    val retained = Unsynchronized.ref ([] : (string * thm) list)
    val started = Time.now ()
    fun loop k blocks previous =
      if k > pairs then previous
      else let val (m, mth) = row false blocks
               val (nxt, eth) = row true m
               val th = prove k nxt previous mth eth
               val _ = if k = pairs orelse is_some (AList.lookup (op =) checkpoints k) then
                 let val half = consume (consume @{thm chunk_half_link} previous) mth
                     val _ = if k = pairs then half_step := SOME half else ()
                 in case AList.lookup (op =) checkpoints k of NONE => ()
                    | SOME name => retained := (name ^ "_previous", previous) :: (name, half) :: !retained end
                 else ()
           in loop (k + 1) nxt th end
    val (blocks, initial) = (case prior of
        NONE => (seed, certify (eq (@{term chunk_pairs} $ list seed $ numeral 0) (list seed)) @{thms chunk_pairs.simps})
      | SOME th =>
          let val (lhs,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of th))
              val expected = @{term chunk_pairs} $ list seed $ numeral start
              val _ = if lhs aconv expected then () else error "Checkpoint seed or index mismatch"
          in (map (snd o HOLogic.dest_number) (HOLogic.dest_list rhs), th) end)
    val result = loop (start+1) blocks initial
    val _ = writeln ("Chunk kernel checkpoint: " ^ Time.toString (Time.- (Time.now (), started)))
    val _ = if null (Thm_Deps.all_oracles [result]) andalso
      not (Thm_Deps.has_skip_proof [result]) then ()
      else error "Seed checkpoint depends on an oracle or skipped proof"
    val _ = writeln ("Distinct M and E block cases: " ^ string_of_int (Inttab.size (!m_rules)) ^
      " / " ^ string_of_int (Inttab.size (!e_rules)))
    val half = the (!half_step)
    val _ = if null (Thm_Deps.all_oracles [half]) andalso not (Thm_Deps.has_skip_proof [half])
      then () else error "Seed half-step depends on an oracle or skipped proof"
    val (_, lthy1) = Local_Theory.note ((Binding.name (prefix ^ "_half_step"), []), [half]) lthy
    val (_, lthy2) = Local_Theory.note ((Binding.name (prefix ^ "_literal"), []), [result]) lthy1
    fun publish (name, th) theory =
      let val _ = if null (Thm_Deps.all_oracles [th]) andalso not (Thm_Deps.has_skip_proof [th])
            then () else error "Untrusted checkpoint"
      in snd (Local_Theory.note ((Binding.name name, []), [th]) theory) end
    val _ = if length (!retained) = 2 * length checkpoints then () else error "Missing checkpoint"
    val lthy' = fold publish (!retained) lthy2
  in lthy' end
fun run seed pairs prefix checkpoints lthy =
  run_from seed 0 pairs prefix checkpoints NONE lthy
end
