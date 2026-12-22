(* Kernel-only assembly of a finite two-sided guarded chain. *)
structure Guard_Chain =
struct
  fun prove_config cut_value growing_first ctxt count near far =
    let
      val (check_row,report) = Guard_Rows.prepare ctxt
      (* Intern edge actions independently. The same far edge may accompany
         different near covers. Neither absolute time nor the opposite edge
         is a premise of an edge theorem. *)
      val actions = Unsynchronized.ref (Termtab.empty: thm Termtab.table)
      val _ = if count > 0 andalso count mod 2 = 0 then ()
        else error "Guard cycle needs a positive even length"
      val natT = @{typ nat}
      fun num n = if n < 0 then error "Negative guard value" else HOLogic.mk_number natT n
      fun ns xs = HOLogic.mk_list natT (map num xs)
      fun guard g = HOLogic.mk_list (HOLogic.listT natT) (map ns g)
      fun row growing birth src dst =
        let
          val key = if growing then @{term guard_gr_sound} $ num birth $ guard src $ guard dst
            else @{term guard_ng_sound} $ guard src $ guard dst
        in
          case Termtab.lookup (!actions) key of
            SOME fact => fact
          | NONE =>
              let val fact = check_row growing birth src dst
                  val _ = actions := Termtab.update (key,fact) (!actions)
              in fact end
        end
      fun cert term rules = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop term)
        (fn {context, ...} => simp_tac (fold Simplifier.add_simp rules context) 1)
      fun consume th fact =
        let val (prem, _) = Logic.dest_implies (Thm.prop_of th)
            val inst = Thm.match (Thm.cterm_of ctxt prem, Thm.cprop_of fact)
        in Thm.implies_elim (Thm.instantiate inst th) fact end
      fun instantiate rule conclusion =
        Thm.instantiate (Thm.match (Thm.cterm_of ctxt (Thm.concl_of rule),
          Thm.cterm_of ctxt conclusion)) rule
      val cut = num cut_value
      fun read_cert g =
        let val expected = hd (nth g (cut_value - 1)) div 100
            val _ = if length g >= cut_value andalso not (null (nth g (cut_value - 1))) andalso
                forall (fn v => v div 100 = expected) (nth g (cut_value - 1))
              then () else error "Guard readout is not constant"
            val index = HOLogic.mk_binop @{const_name minus} (cut, num 1)
            val goal = @{term guard_reads_digit} $ guard g $ index $ num expected
        in cert goal @{thms guard_reads_digit_def t_d0_def} end
      fun subset_cert source dest =
        let val goal = @{term guard_subset} $ guard source $ guard dest
        in Goal.prove ctxt [] [] (HOLogic.mk_Trueprop goal)
          (fn {context, ...} =>
            REPEAT_DETERM (resolve_tac context [@{thm guard_subset_cons}] 1 THEN
              SOLVED' (simp_tac context) 1) THEN
              resolve_tac context [@{thm guard_subset_nil}] 1) end
      (* Each memoized action depends on one oriented edge alone. Keep
         the continuations separate so the far cycle can recur while the
         near cover changes. No phase table or supplied output word. *)
      fun edge grow g =
        let val (dst,b) = Guard_Generation.step grow g
        in (dst, row grow b g dst) end
      fun finish n f =
        let val left = subset_cert n near
            val right = subset_cert f far
            val goal = HOLogic.mk_Trueprop
              (@{term guard_reaches} $ num 0 $ (if growing_first then @{term False} else @{term True}) $
                cut $ guard n $ guard f $ guard n $ guard f $ ns [] $ ns [])
        in (instantiate @{thm guard_reaches_zero} goal,left,right) end
      fun contained xs ys = ListPair.allEq
        (fn (src,dst) => forall (member (op =) dst) src) (xs,ys)
      (* Stop on a simultaneous oriented inclusion, never on a matching
         output digit alone. The fuel bounds discovery, not induction. *)
      fun compose remaining grow n f =
        if remaining < count andalso grow = growing_first andalso
            contained n near andalso contained f far then finish n f
        else if remaining = 0 then error "No joint edge return"
        else
            let val (n',a) = edge grow n
                val (f',b) = edge (not grow) f
                val (tail,left,right) = compose (remaining-1) (not grow) n' f'
                val (rule,ng,gr) = if grow then (@{thm guard_reaches_step_gr},b,a)
                  else (@{thm guard_reaches_step_ng},a,b)
                val result = fold (fn fact => fn th => consume th fact)
                  [ng,gr,read_cert n,tail] rule
            in (result,left,right) end
      val (chain,near_close,far_close) = compose count growing_first near far
      val _ = writeln ("Distinct edge actions " ^ string_of_int (Termtab.size (!actions)))
      val _ = report ()
      val _ = if null (Thm_Deps.all_oracles [chain, near_close, far_close]) andalso
          not (Thm_Deps.has_skip_proof [chain, near_close, far_close])
        then () else error "Guard chain depends on an oracle or skipped proof"
    in (chain, near_close, far_close) end
end
