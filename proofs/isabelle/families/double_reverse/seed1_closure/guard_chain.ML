(* Kernel-only assembly of a finite two-sided guarded chain. *)
structure Guard_Chain =
struct
  fun prove ctxt near far births reads =
    let
      val (row,report) = Guard_Rows.prepare ctxt
      val count = length births
      val _ = if count = 576 andalso length reads = count andalso
          length near = count + 1 andalso length far = count + 1
        then () else error "Guard chain needs 576 transitions and 577 phases"
      val natT = @{typ nat}
      fun num n = if n < 0 then error "Negative guard value" else HOLogic.mk_number natT n
      fun ns xs = HOLogic.mk_list natT (map num xs)
      fun guard g = HOLogic.mk_list (HOLogic.listT natT) (map ns g)
      fun cert term rules = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop term)
        (fn {context, ...} => simp_tac (fold Simplifier.add_simp rules context) 1)
      fun consume th fact =
        let val (prem, _) = Logic.dest_implies (Thm.prop_of th)
            val inst = Thm.match (Thm.cterm_of ctxt prem, Thm.cprop_of fact)
        in Thm.implies_elim (Thm.instantiate inst th) fact end
      fun instantiate rule conclusion =
        Thm.instantiate (Thm.match (Thm.cterm_of ctxt (Thm.concl_of rule),
          Thm.cterm_of ctxt conclusion)) rule
      val na = Array.fromList near
      val fa = Array.fromList far
      val ba = Array.fromList births
      val ra = Array.fromList reads
      val cut = num 109
      fun read_cert phase =
        let val g = Array.sub (na, phase)
            val expected = Array.sub (ra, phase)
            val _ = if length g > 108 andalso not (null (nth g 108)) andalso
                forall (fn v => v div 100 = expected) (nth g 108)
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
      val started = Time.now ()
      fun mark label = writeln (label ^ " " ^ Time.toString (Time.- (Time.now (), started)))
      val near_close = subset_cert (Array.sub (na, count)) (Array.sub (na, 0))
      val far_close = subset_cert (Array.sub (fa, count)) (Array.sub (fa, 0))
      val _ = mark "subset"
      val end_near = guard (Array.sub (na, count))
      val end_far = guard (Array.sub (fa, count))
      val zero_goal = HOLogic.mk_Trueprop
        (@{term guard_reaches} $ num 0 $ @{term True} $ cut $ end_near $ end_far $
          end_near $ end_far $ ns [] $ ns [])
      val base = instantiate @{thm guard_reaches_zero} zero_goal
      val rows = Unsynchronized.ref Time.zeroTime
      val readout = Unsynchronized.ref Time.zeroTime
      val linking = Unsynchronized.ref Time.zeroTime
      fun record total start =
        let val stop = Time.now ()
            val _ = total := Time.+ (!total, Time.- (stop,start))
        in stop end
      fun build i tail =
        if i < 0 then tail
        else let
          val _ = if i mod 16 = 15 then writeln ("Guard phase " ^ string_of_int i) else ()
          val started_row = Time.now ()
          val growing_near = i mod 2 = 1
          val birth = Array.sub (ba, i)
          val ng = if growing_near then row false 0
              (Array.sub (fa, i)) (Array.sub (fa, i + 1))
            else row false 0
              (Array.sub (na, i)) (Array.sub (na, i + 1))
          val gr = if growing_near then row true birth
              (Array.sub (na, i)) (Array.sub (na, i + 1))
            else row true birth
              (Array.sub (fa, i)) (Array.sub (fa, i + 1))
          val started_read = record rows started_row
          val rd = read_cert i
          val started_link = record readout started_read
          val rule = if growing_near then @{thm guard_reaches_step_gr}
            else @{thm guard_reaches_step_ng}
          val chain = fold (fn fact => fn th => consume th fact) [ng, gr, rd, tail] rule
          val _ = record linking started_link
        in build (i - 1) chain end
      val chain = build (count - 1) base
      val _ = mark "chain"
      val _ = writeln ("Times rows " ^ Time.toString (!rows) ^ " readout " ^
        Time.toString (!readout) ^ " linking " ^ Time.toString (!linking))
      val _ = report ()
      val _ = if null (Thm_Deps.all_oracles [chain, near_close, far_close]) andalso
          not (Thm_Deps.has_skip_proof [chain, near_close, far_close])
        then () else error "Guard chain depends on an oracle or skipped proof"
    in (chain, near_close, far_close) end
end
