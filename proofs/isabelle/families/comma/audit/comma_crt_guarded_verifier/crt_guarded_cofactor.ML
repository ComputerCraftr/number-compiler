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

  fun advance_mask domain mask =
    let
      val bits = IntInf.fromInt mask
      fun bit i = IntInf.<< (1, Word.fromInt i)
      fun rotate i acc =
        if IntInf.andb (bits,bit i) <> 0
        then IntInf.orb (acc,bit ((i+1) mod domain))
        else acc
    in IntInf.toInt (fold rotate (0 upto (domain-1)) 0) end

  (* The cached theorem is local to a fixed arena, and speaks only about
     its owning lane. Every requested full box is checked separately. *)
  structure Edge_Keys = Table (
    type key = int * (int * int)
    val ord = prod_ord int_ord (prod_ord int_ord int_ord)
  )

  type edge_issuer = {selected: int list -> int -> int -> thm,
    receiving: int list -> int -> int -> thm, stats: unit -> {issued: int,reused: int}}

  fun make_edges ctxt graph: edge_issuer =
    let
      val cache = Unsynchronized.ref Edge_Keys.empty
      val hits = Unsynchronized.ref 0
      fun lane_proof parent_id child_id lane =
        let
          val key = (parent_id,(child_id,lane))
        in (case Edge_Keys.lookup (!cache) key of
          SOME proof => (hits := !hits + 1; proof)
        | NONE =>
            let
              val parent: node = get graph parent_id
              val child: node = get graph child_id
              val (axis,links) = (case #shape parent of Decision view => view
                | Literal _ => error "A literal has no CRT edge")
              val domain = nth domains axis
              val selected = (case get_first (fn (bits,id) =>
                if id = child_id then SOME bits else NONE) links of
                  SOME bits => bits | NONE => error "CRT decision does not have the requested edge")
              val lane_term = residues domain lane
              val _ = if IntInf.andb (IntInf.fromInt lane,IntInf.fromInt selected) = IntInf.fromInt lane
                then () else error "CRT edge does not cover the requested cofactor"
              val parent_read = Thm.term_of (#read parent)
              val child_read = Thm.term_of (#read child)
              val (_,edges) = Term.dest_comb (Thm.term_of (body parent))
              val clock = Free ("crt_clock",clockT)
              val axis_term = @{term comma_crt_axis} $ clock $ nat axis
              val condition = HOLogic.mk_Trueprop (HOLogic.mk_mem (axis_term,lane_term))
              val result = HOLogic.mk_Trueprop (HOLogic.mk_eq (parent_read $ clock,child_read $ clock))
              val inputs = [("c",clock),("axis",nat axis),("edges",edges),
                ("lane",lane_term),("active",residues domain selected),("read",child_read)]
              val introduce = Drule.infer_instantiate ctxt
                (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t)) inputs)
                @{thm comma_crt_choose_on_lane}
              val proof = Goal.prove ctxt ["crt_clock"] [condition] result (fn {context,prems} =>
                let val scalar = context |> Simplifier.add_simps
                  @{thms list.set insert_iff empty_iff fst_conv snd_conv nth_Cons' Let_def}
                in Local_Defs.unfold0_tac context (map Lazy.force (the_list (#definition parent))) THEN
                  resolve_tac context [introduce] 1 THEN
                  resolve_tac context prems 1 THEN auto_tac scalar end)
              val _ = cache := Edge_Keys.update_new (key,proof) (!cache)
            in proof end)
        end
      fun checked receiving masks parent_id child_id =
        let
          val parent: node = get graph parent_id
          val (axis,_) = (case #shape parent of Decision view => view
            | Literal _ => error "A literal has no CRT edge")
          val masks_term = guard masks
          val domain = nth domains axis
          val original_lane = nth masks axis
          val lane = if receiving then advance_mask domain original_lane else original_lane
          val clock = Free ("crt_clock",clockT)
          val queried = if receiving then @{term comma_summary_clock_next} $ clock else clock
          val fact = Drule.infer_instantiate ctxt
            [(("crt_clock",0),Thm.cterm_of ctxt queried)] (lane_proof parent_id child_id lane)
          val condition = HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,@{term comma_crt_box} $ masks_term))
          val result = Thm.concl_of fact
          val lane_rule = Drule.infer_instantiate ctxt
            (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t))
              [("c",clock),("masks",masks_term),("axis",nat axis),("lane",residues domain lane)])
            (if receiving then @{thm comma_crt_next_lane} else @{thm comma_crt_box_lane_into})
        in Goal.prove ctxt ["crt_clock"] [condition] result (fn {context,prems} =>
          let val scalar = context |> Simplifier.add_simps
            @{thms list.set insert_iff empty_iff fst_conv snd_conv nth_Cons' Let_def}
          in resolve_tac context [fact] 1 THEN resolve_tac context [lane_rule] 1 THEN
            resolve_tac context prems 1 THEN auto_tac scalar end)
        end
    in {selected=checked false,receiving=checked true,
      stats=fn () => {issued=Edge_Keys.size (!cache),reused= !hits}} end

  fun selected_edge ctxt graph = #selected (make_edges ctxt graph)
  fun receiving_edge ctxt graph = #receiving (make_edges ctxt graph)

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

  (* Projection leaves a variable-independent guard coordinate free.
     A certificate proved for the resulting larger box can only be used
     after the kernel validates inclusion of the actual queried rectangle. *)
  structure Box_Pairs = Table (
    type key = int list * int list
    val ord = prod_ord (list_ord int_ord) (list_ord int_ord)
  )

  (* Inclusion depends only on the concrete masks, not on the output being
     compared. Retain its checked theorem within the issuing proof scope. *)
  fun make_weaken ctxt =
    let
      val inclusions = Unsynchronized.ref Box_Pairs.empty
      fun scalar narrow wide =
        (case Box_Pairs.lookup (!inclusions) (narrow,wide) of
          SOME th => th
        | NONE =>
            let
              val inner = guard narrow
              val outer = guard wide
              val goal = HOLogic.mk_Trueprop
                (@{term "(\<and>)"} $
                  (@{term "length :: nat set list \<Rightarrow> nat"} $ outer
                    |> (fn t => HOLogic.mk_eq (t,HOLogic.mk_number @{typ nat} 4))) $
                  (@{term "\<lambda>narrow wide :: nat set list. \<forall>i<4. narrow ! i \<subseteq> wide ! i"}
                    $ inner $ outer))
              val th = Goal.prove ctxt [] [] goal (fn {context,...} =>
                let val ss = context |> Simplifier.add_simps
                  @{thms list.set nth_Cons' comma_crt_all_four}
                in simp_tac ss 1 THEN auto_tac ss end)
              val _ = inclusions := Box_Pairs.update_new ((narrow,wide),th) (!inclusions)
            in th end)
      fun weaken narrow wide property fact =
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
            val checked = scalar narrow wide
            val size = checked RS @{thm conjunct1}
            val subsets = checked RS @{thm conjunct2}
          in
            Goal.prove ctxt ["crt_clock"] [queried] result (fn {context,prems} =>
              resolve_tac context [fact] 1 THEN
              resolve_tac context [transport] 1 THEN
              resolve_tac context prems 1 THEN
              resolve_tac context [size] 1 THEN
              resolve_tac context [subsets] 1)
          end
    in weaken end

  fun weaken ctxt = make_weaken ctxt

end
