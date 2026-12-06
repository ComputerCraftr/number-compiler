(* Issue an exact receiver on a nonempty rectangle of the four CRT ports.
   Numeric masks are local coordinates. The kernel checks the selected
   branch, including exclusion of every other output on the rectangle. *)
structure Comma_CRT_Guarded_Cofactor =
struct
  open Comma_CRT_Proposals

  fun residues modulus mask =
    let
      val bits = IntInf.fromInt mask
      fun bit i = IntInf.<< (1, Word.fromInt i)
      val _ = if 0 < bits andalso bits < bit modulus then ()
        else error "Empty or foreign mask in a CRT cofactor"
    in HOLogic.mk_set @{typ nat}
      (map nat (filter (fn index => IntInf.andb (bits,bit index) <> 0) (0 upto (modulus-1)))) end

  fun guard masks =
    if length masks = length domains then
      HOLogic.mk_list (HOLogic.mk_setT @{typ nat}) (map2 residues domains masks)
    else error "A CRT cofactor must bind all four ports"

  fun selected_edge ctxt graph masks parent_id child_id =
    let
      val parent: node = get graph parent_id
      val child: node = get graph child_id
      val (axis, links) = (case #shape parent of
        Decision view => view | Literal _ => error "A literal has no CRT edge")
      val selected = (case get_first (fn (bits,id) => if id = child_id then SOME bits else NONE) links of
        SOME bits => bits | NONE => error "CRT decision does not have the requested edge")
      val parent_read = Thm.term_of (#read parent)
      val child_read = Thm.term_of (#read child)
      val (_, edges) = Term.dest_comb (Thm.term_of (body parent))
      val active = residues (nth domains axis) selected
      val masks_term = guard masks
      val lane = IntInf.fromInt (nth masks axis)
      val _ = if IntInf.andb (lane,IntInf.fromInt selected) = lane then ()
        else error "CRT edge does not cover the requested cofactor"
      val clock = Free ("crt_clock",clockT)
      val condition = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock, @{term comma_crt_box} $ masks_term))
      val result = HOLogic.mk_Trueprop (HOLogic.mk_eq (parent_read $ clock,child_read $ clock))
      val inputs = [("c",clock),("masks",masks_term),("axis",nat axis),("edges",edges),
        ("active",active),("read",child_read)]
      val introduce = Drule.infer_instantiate ctxt
        (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t)) inputs)
        @{thm comma_crt_choose_on_edge}
    in
      Goal.prove ctxt ["crt_clock"] [condition] result (fn {context,prems} =>
        let
          val scalar = context |> Simplifier.add_simps
            @{thms list.set insert_iff empty_iff fst_conv snd_conv nth_Cons' Let_def}
        in
          Local_Defs.unfold0_tac context (the_list (#definition parent)) THEN
          resolve_tac context [introduce] 1 THEN
          resolve_tac context prems 1 THEN
          auto_tac scalar
        end)
    end

  fun join_on ctxt fixes clock masks axis parts property =
    let
      val port_set = HOLogic.mk_setT @{typ nat}
      val domain = if 0 <= axis andalso axis < length domains then nth domains axis
        else error "CRT join names a foreign clock coordinate"
      val lanes = HOLogic.mk_list port_set (map (residues domain o fst) parts)
      val masks_term = guard masks
      val condition = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock, @{term comma_crt_box} $ masks_term))
      val result = HOLogic.mk_Trueprop (Envir.beta_norm (property $ clock))
      val coordinate = fold (fn _ => fn n => @{term Suc} $ n) (1 upto axis) (nat 0)
      val inputs = [("c",clock),("masks",masks_term),("axis",coordinate),
        ("parts",lanes),("P",property)]
      val introduce = Drule.infer_instantiate ctxt
        (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t)) inputs)
        @{thm comma_crt_guarded_join_list}
    in
      Goal.prove ctxt fixes [condition] result (fn {context,prems} =>
        let
          val scalar = context |> Simplifier.add_simps @{thms list.set nth_Cons'}
          val clauses = put_simpset HOL_basic_ss context |> Simplifier.add_simps
            @{thms list_all_Nil_iff list_all_Cons_iff comma_crt_child_def list_update.simps nat.case}
          fun checkpoint label tactic state =
            (case Seq.pull (tactic state) of
              SOME (first,rest) => Seq.cons first rest
            | NONE => error ("CRT join failed to check " ^ label ^ ": " ^
                Syntax.string_of_term context (Thm.term_of (Thm.cprem_of state 1))))
          fun prove [] = resolve_tac context @{thms TrueI} 1
            | prove ((_,checked)::rest) =
                resolve_tac context @{thms conjI} 1 THEN
                resolve_tac context @{thms impI} 1 THEN
                resolve_tac context [checked] 1 THEN
                assume_tac context 1 THEN prove rest
        in
          checkpoint "the requested conclusion" (resolve_tac context [introduce] 1) THEN
          checkpoint "the number of ports" (SOLVED' (simp_tac scalar) 1) THEN
          checkpoint "the split coordinate" (SOLVED' (simp_tac scalar) 1) THEN
          checkpoint "exact coverage" (SOLVED' (SELECT_GOAL (auto_tac scalar)) 1) THEN
          simp_tac clauses 1 THEN
          checkpoint "the ordered child conclusions" (prove parts) THEN
          checkpoint "the queried guard" (resolve_tac context prems 1)
        end)
    end

  fun join ctxt = join_on ctxt ["crt_clock"] (Free ("crt_clock",clockT))

  fun advance_mask domain mask =
    let
      val bits = IntInf.fromInt mask
      fun bit i = IntInf.<< (1, Word.fromInt i)
      fun rotate i acc =
        if IntInf.andb (bits,bit i) <> 0
        then IntInf.orb (acc,bit ((i+1) mod domain))
        else acc
    in IntInf.toInt (fold rotate (0 upto (domain-1)) 0) end

  (* Pull back the receiving cofactor, including the wrap at each port.
     Both the old and new rectangles are certified by the kernel. *)
  fun receiving_edge ctxt graph masks parent child =
    let
      val before_box = guard masks
      val receiving = map2 advance_mask domains masks
      val after_box = guard receiving
      val edge = selected_edge ctxt graph receiving parent child
      val clock = Free ("crt_clock",clockT)
      val advanced = @{term comma_summary_clock_next} $ clock
      val proof = Drule.infer_instantiate ctxt
        [(("crt_clock",0),Thm.cterm_of ctxt advanced)] edge
      val proposition = Thm.concl_of proof
      val premise = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock,@{term comma_crt_box} $ before_box))
      val transport = Drule.infer_instantiate ctxt
        (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t))
          [("c",clock),("here",before_box),("receiving",after_box)])
        @{thm comma_crt_next_box}
    in
      Goal.prove ctxt ["crt_clock"] [premise] proposition (fn {context,prems} =>
        let
          val scalar = context |> Simplifier.add_simps
            @{thms comma_crt_all_four list.set nth_Cons' fst_conv snd_conv}
        in
          resolve_tac context [proof] 1 THEN
          resolve_tac context [transport] 1 THEN
          resolve_tac context prems 1 THEN
          simp_tac scalar 1 THEN
          auto_tac scalar
        end)
    end

  (* Projection leaves a variable-independent guard coordinate free.
     A certificate proved for the resulting larger box can only be used
     after the kernel validates inclusion of the actual queried rectangle. *)
  fun weaken ctxt narrow wide property fact =
    if narrow = wide then fact
    else
      let
        val outer = guard wide
        val inner = guard narrow
        val clock = Free ("crt_clock",clockT)
        val queried = HOLogic.mk_Trueprop (HOLogic.mk_mem
          (clock, @{term comma_crt_box} $ inner))
        val result = HOLogic.mk_Trueprop (Envir.beta_norm (property $ clock))
        val transport = Drule.infer_instantiate ctxt
          (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t))
            [("c",clock),("narrow",inner),("wide",outer)])
          @{thm comma_crt_weaken_box}
      in
        Goal.prove ctxt ["crt_clock"] [queried] result (fn {context,prems} =>
          let
            val scalar = context |> Simplifier.add_simps
              @{thms list.set nth_Cons' comma_crt_all_four}
          in
            resolve_tac context [fact] 1 THEN
            resolve_tac context [transport] 1 THEN
            resolve_tac context prems 1 THEN
            simp_tac scalar 1 THEN
            auto_tac scalar
          end)
      end
end
