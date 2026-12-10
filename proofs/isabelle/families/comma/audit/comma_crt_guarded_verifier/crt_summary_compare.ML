(* Local recurrence certificates compare issued ordered readouts on the same
   guard. The receiving operand is evaluated on the next CRT clock. *)
structure Comma_CRT_Summary_Compare =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Proofs = Table (type key = int * (int * int list)
    val ord = prod_ord int_ord (prod_ord int_ord (list_ord int_ord)))

  fun overlap left right =
    IntInf.toInt (IntInf.andb (IntInf.fromInt left,IntInf.fromInt right))

  fun pullback domain mask =
    (* Inverse of the one-step rotation used by receiving_edge. *)
    fold (fn _ => Cofactor.advance_mask domain) (1 upto (domain-1)) mask

  fun select parts index value =
    map_index (fn (i,entry) => if i = index then value else entry) parts

  type reader = {arena: node Inttab.table, id: int, receiving: bool}

  fun node ({arena,id,...}: reader): node = get arena id
  fun decide reader =
    (case #shape (node reader) of Decision (axis,_) => axis | Literal _ => length domains)

  fun expression (reader: reader) c =
    Thm.term_of (#read (node reader)) $
      (if #receiving reader then @{term comma_summary_clock_next} $ c else c)

  fun edge_of axis lane (reader as {arena,id,receiving}: reader) =
    (case #shape (node reader) of
      Decision (selected,edges) =>
        if selected > axis then [(lane,reader)]
        else if selected < axis then error "CRT comparison skipped an unresolved port"
        else
          let
            val domain = nth domains axis
            fun section (mask,target) =
              let val part = overlap lane (if receiving then pullback domain mask else mask)
              in if part = 0 then NONE
                 else SOME (part,{arena=arena,id=target,receiving=receiving}: reader) end
          in map_filter section edges end
    | Literal _ => [(lane,reader)])

  val clock = Free ("crt_clock",clockT)
  fun prove_here ctxt masks p tactic =
    let
      val guard = @{term comma_crt_box} $ Cofactor.guard masks
      val premise = HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,guard))
      val goal = HOLogic.mk_Trueprop (Envir.beta_norm (p $ clock))
    in Goal.prove ctxt ["crt_clock"] [premise] goal tactic end

  local
  fun successor_output value =
    @{term "map_option (\<lambda>(h,l :: comma_decade_terminal). (Suc h,l))"} $ value

  fun make_counted_using cache shared trivial weaken reserve ctxt output current receiving
      (current_edges: Cofactor.edge_issuer) (receiving_edges: Cofactor.edge_issuer) =
    let
      val full = map (fn width => IntInf.toInt (IntInf.<< (1,Word.fromInt width)) - 1) domains
      val result_type = fastype_of (expression current clock)
      val value = Free ("crt_output_value",fastype_of (expression receiving clock))
      val function = Term.lambda value (output value)
      val congruence = Drule.infer_instantiate ctxt
        [(("f",0),Thm.cterm_of ctxt function)] @{thm arg_cong}
      fun predicate left right = lambda clock
        (HOLogic.eq_const result_type $ expression left clock $ output (expression right clock))
      fun restrict (edges: Cofactor.edge_issuer) box (parent: reader) (child: reader) =
        if #id parent = #id child then NONE
        else SOME ((if #receiving parent then #receiving edges else #selected edges)
          box (#id parent) (#id child))
      (* No discharged input coordinate is retained as a proof identifier.
         Both operands and their direction are fixed by this invocation. *)
      fun check box left right =
        let
          val first = if trivial left right then length domains else Int.min (decide left,decide right)
          val active = map_index (fn (axis,mask) => if axis < first then nth full axis else mask) box
          val key = (#id left,(#id right,active))
          val fact = (case Proofs.lookup (!cache) key of
              SOME proved => (shared := !shared + 1; proved)
            | NONE => let
                val _ = reserve ()
                val proved = issue active left right
                in
                cache := Proofs.update_new (key,proved) (!cache);
                proved
              end)
        in weaken box active (predicate left right) fact end
      and issue box left right =
        let
          val axis = Int.min (decide left,decide right)
          val p = predicate left right
        in
          if axis = length domains orelse
            (Thm.term_of (#read (node left)) aconv Thm.term_of (#read (node right)) andalso
              #receiving left = #receiving right) then
            prove_here ctxt box p (fn {context,...} => simp_tac context 1)
          else
            let
              val lane = nth box axis
              val inputs = edge_of axis lane left
              val outputs = edge_of axis lane right
              fun group (left_mask,left_child) (right_mask,right_child) =
                let val mask = overlap left_mask right_mask
                in if mask = 0 then NONE else SOME (mask,left_child,right_child) end
              fun lift (mask,left_child,right_child) =
                let
                  val child_box = select box axis mask
                  val child = check child_box left_child right_child
                  val left_edge = restrict current_edges child_box left left_child
                  val right_edge = restrict receiving_edges child_box right right_child
                  val lifted = prove_here ctxt child_box p (fn {context,prems} =>
                    let
                      val middle = child OF prems
                      val with_left = (case left_edge of NONE => middle
                        | SOME proof => @{thm trans} OF [proof OF prems,middle])
                      val result = (case right_edge of NONE => with_left
                        | SOME proof =>
                            let
                              val output_edge = (congruence OF [proof OF prems])
                                |> Conv.fconv_rule Drule.beta_eta_conversion
                              val reversed = @{thm sym} OF [output_edge]
                            in @{thm trans} OF [with_left,reversed] end)
                      val normalized = Conv.fconv_rule Drule.beta_eta_conversion result
                    in SOLVED' (resolve_tac context [normalized]) 1 end)
                in (mask,lifted) end
              val parts = maps (fn input => map_filter (group input) outputs) inputs
              val cases = map lift parts
            in
              (case cases of
                [(mask,proof)] => if mask = lane then proof
                  else error "CRT comparison failed to cover the only child"
              | [] => error "CRT comparison has no live cofactor"
              | _ => Cofactor.join ctxt box axis cases p)
            end
        end
      fun run masks =
        let
          val issued = Proofs.size (!cache)
          val reused = !shared
          val _ = Cofactor.guard masks
          val proof = check masks current receiving
        in {proof=proof,issued=Proofs.size (!cache)-issued,reused= !shared-reused} end
    in run end

  fun make_fresh weaken reserve ctxt output current receiving current_edges receiving_edges =
    make_counted_using (Unsynchronized.ref Proofs.empty) (Unsynchronized.ref 0) (K (K false))
      weaken reserve ctxt output current receiving current_edges receiving_edges
  in
  fun make_counted reserve ctxt output (current: reader) (receiving: reader) =
    make_fresh (Cofactor.make_weaken ctxt) reserve ctxt output current receiving
      (Cofactor.make_edges ctxt (#arena current)) (Cofactor.make_edges ctxt (#arena receiving))

  (* The factory constructs both readers itself, so its shared edge issuer
     cannot be paired with a foreign arena. Its lifetime is one root check. *)
  fun summary_scope ctxt arena =
    let
      val raw_edges = Cofactor.make_edges ctxt arena
      val weaken = Cofactor.make_weaken ctxt
      val comparisons = Unsynchronized.ref Proofs.empty
      val comparison_hits = Unsynchronized.ref 0
      val retained_pairs = Inttab.size arena
      (* A fixed finite arena has at most one key per edge and nonempty lane.
         This bound adds no new request or proof-budget policy. *)
      fun edge_bound (_,row: node) total = (case #shape row of
          Literal _ => total
        | Decision (axis,edges) => total + IntInf.fromInt (length edges) *
            (IntInf.<< (1,Word.fromInt (nth domains axis)) - 1))
      val capacity = Inttab.fold edge_bound arena (0: IntInf.int)
      fun bounded issue masks parent child =
        let val proof = issue masks parent child
            val _ = if IntInf.fromInt (#issued (#stats raw_edges ())) <= capacity then ()
              else error "CRT summary edge scope exceeded its finite arena bound"
        in proof end
      val shared: Cofactor.edge_issuer = {selected=bounded (#selected raw_edges),
        receiving=bounded (#receiving raw_edges),stats= #stats raw_edges}
      fun read id receiving: reader =
        let val row = get arena id
            val _ = if #kind row = Summary then () else error "CRT summary scope needs Summary readers"
        in {arena=arena,id=id,receiving=receiving} end
      (* A scope owns the arena, receiving direction, and successor lift.
         Their ordered reader pair has the same meaning on every checked cofactor.
         Keep the prior proof bank bounded between requests; a new comparison
         still charges its own caller for each newly issued proof. *)
      fun under reserve current_id receiving_id =
        let
          val current = read current_id false
          val receiving = read receiving_id true
          val _ = if Proofs.size (!comparisons) > retained_pairs
            then comparisons := Proofs.empty else ()
        in make_counted_using comparisons comparison_hits (K (K false))
          weaken reserve ctxt successor_output current receiving shared shared end
      fun stop reserve current_id code =
        let
          val literal = materialize ctxt 1 [Items [String "summary",Number 0,Number code]]
          val child: reader = {arena=literal,id=0,receiving=false}
        in make_fresh weaken reserve ctxt I (read current_id false) child
          shared (Cofactor.make_edges ctxt literal) end
    in {under=under,stop=stop,stats= #stats shared} end

  (* Both sides have the same clock and the same output type and operation.
     Therefore a solved reader pair/cofactor can be shared across source joins. *)
  fun control_scope ctxt arena capacity =
    let
      val cache = Unsynchronized.ref Proofs.empty
      val reused = Unsynchronized.ref 0
      val edges = Cofactor.make_edges ctxt arena
      val claimed = Unsynchronized.ref 0
      val weaken = Cofactor.make_weaken ctxt
      fun read id: reader =
        let val row = get arena id
            val _ = if #kind row = Control then () else error "CRT control scope needs Control readers"
        in {arena=arena,id=id,receiving=false} end
      fun compare reserve current receiving =
        let
          fun same (left: reader) (right: reader) = #id left = #id right
          fun charge () =
            if !claimed < capacity then (reserve (); claimed := !claimed+1)
            else error "CRT control scope exceeds its pair proof capacity"
        in make_counted_using cache reused same weaken charge ctxt I
          (read current) (read receiving) edges edges end
    in {compare=compare,issued=fn () => Proofs.size (!cache),reused=fn () => !reused} end

  fun compare_counted reserve ctxt masks output current receiving =
    make_counted reserve ctxt output current receiving masks

  fun compare ctxt = compare_counted (K ()) ctxt

  fun make_under_guard reserve ctxt (current: reader) (receiving: reader) =
    if #kind (node current) = Summary andalso #kind (node receiving) = Summary andalso
        not (#receiving current) andalso #receiving receiving then
      make_counted reserve ctxt successor_output current receiving
    else error "CRT successor comparison requires current and transported summaries"

  fun under_guard ctxt masks current receiving =
    make_under_guard (K ()) ctxt current receiving masks

  fun same_clock ctxt masks (current: reader) (successor: reader) =
    if #kind (node current) = Control andalso #kind (node successor) = Control andalso
        not (#receiving current) andalso not (#receiving successor) then
      compare ctxt masks I current successor
    else error "CRT same-clock comparison requires ordered Control responses"

  end
end
