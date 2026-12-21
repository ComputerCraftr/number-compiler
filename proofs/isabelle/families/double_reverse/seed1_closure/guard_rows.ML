(* Each finite head is solved by HOL simplification and cached by its exact
   proposition. Row composition uses the checked rules in Guard_Rules. *)
structure Guard_Rows =
struct
fun prepare ctxt =
 let val cache = Unsynchronized.ref (Termtab.empty: thm Termtab.table)
    val arithmetic = Unsynchronized.ref Time.zeroTime
    val contextual = Unsynchronized.ref Time.zeroTime
    val hits = Unsynchronized.ref 0
    fun timed total f =
      let val start = Time.now ()
          val result = f ()
          val _ = total := Time.+ (!total, Time.- (Time.now (),start))
      in result end
    val carry = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
    val step = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
    val natT = @{typ nat}
    val numbers = Vector.tabulate (1001, HOLogic.mk_number natT)
    fun num n = Vector.sub (numbers,n)
    val simps = @{thms ng_step_def gr_step_def gr_birth_def t_pack_def t_d0_def t_d1_def t_d2_def t_carry_def decimal_double_bit_def}
    val ss = fold Simplifier.add_simp simps ctxt
    fun consume th fact =
      let val inst = Thm.match (Thm.cprem_of th 1, Thm.cprop_of fact)
      in Thm.implies_elim (Thm.instantiate inst th) fact end
    fun apply_facts th facts = fold (fn fact => fn rule => consume rule fact) facts th
    fun memoize build =
      let val table = Unsynchronized.ref Inttab.empty
      in fn k => case Inttab.lookup (!table) k of SOME value => value | NONE =>
        let val value = timed arithmetic (fn () => build k)
            val _ = table := Inttab.update (k,value) (!table)
        in value end end
    fun check term = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop term) (fn _ => simp_tac ss 1)
    fun bool n = if n=1 then @{term True} else @{term False}
    val small = memoize (fn d => check (HOLogic.mk_binrel @{const_name less} (num d, num 10)))
    val pack = memoize (fn t => check (HOLogic.mk_eq
        (@{term t_pack} $ num (t div 100) $ num (t div 10 mod 10) $ num (t mod 10),num t)))
    val parts = memoize (fn t =>
      let val inputs = [small (t div 100),small (t div 10 mod 10),small (t mod 10),pack t]
      in map (fn th => apply_facts th inputs) @{thms packed_guard_facts} end)
    val bit_thm = memoize (fn d => check (HOLogic.mk_eq
        (@{term decimal_double_bit} $ num d,bool (d div 5))))
    fun get_inlet grow p =
      let val key = if grow then p+1000 else p
      in case Inttab.lookup (!carry) key of SOME th => (hits := !hits+1; th) | NONE =>
        let val th = if grow then apply_facts @{thm right_inlet_fact}
                [nth (parts p) 3, bit_thm (p mod 10)]
              else apply_facts @{thm left_inlet_fact} [nth (parts p) 1, bit_thm (p div 100)]
            val _ = carry := Inttab.update (key,th) (!carry)
        in th end end
    fun digit d incoming result = check (HOLogic.mk_eq
      (HOLogic.mk_binop @{const_name modulo} (HOLogic.mk_binop @{const_name plus}
          (HOLogic.mk_binop @{const_name times} (num 2,num d),incoming),num 10),num result))
    val outer = memoize (fn key =>
      let val d = key div 2 and c = key mod 2
      in digit d (@{term "If :: bool => nat => nat => nat"} $ bool c $ num 1 $ num 0) (key mod 10) end)
    val inner = memoize (fn key =>
      let val d = key div 10 and a = key mod 10
      in digit d (@{term t_carry} $ num a) ((2*d+a div 5) mod 10) end)
    fun get_step grow t bit u =
      let val key = (if grow then 2000 else 0) + 2*t+bit
      in case Inttab.lookup (!step) key of SOME th => (hits := !hits+1; th) | NONE =>
        let val a = t div 100 and b = t div 10 mod 10 and d = t mod 10
            val cells = if grow then [inner (10*a+b), inner (10*b+d), outer (2*d+bit)]
              else [outer (2*a+bit), inner (10*b+a), inner (10*d+b)]
            val th = apply_facts (if grow then @{thm gr_unpack_step} else @{thm ng_unpack_step})
              (take 4 (parts t) @ cells @ [pack u])
            val _ = step := Inttab.update (key,th) (!step)
        in th end end
    fun singleton grow p t u =
      let val bit = if grow then p mod 10 div 5 else p div 500
          val rule = if grow then @{thm gr_packed_single} else @{thm ng_packed_single}
      in apply_facts rule [get_inlet grow p, get_step grow t bit u] end
    val listT = HOLogic.listT natT
    val gridT = HOLogic.listT listT
    val cons = Thm.cterm_of ctxt (HOLogic.cons_const listT)
    val nil_grid = Thm.cterm_of ctxt (HOLogic.mk_list listT [])
    fun cell xs = Thm.cterm_of ctxt (HOLogic.mk_list natT (map num xs))
    fun push x xs = Thm.apply (Thm.apply cons x) xs
    fun inst rule cells grids =
      let fun sub T (name,value) = (((name,0),T),value)
      in Thm.instantiate (TVars.empty, Vars.make (map (sub listT) cells @ map (sub gridT) grids)) rule end
    fun eliminate th fact = Thm.implies_elim th fact
    fun head th =
      let val goal = Thm.term_of (Thm.cprem_of th 1)
          val fact = (case Termtab.lookup (!cache) goal of SOME hit => hit | NONE =>
            let val proved = timed contextual (fn () => Goal.prove ctxt [] [] goal (fn _ => simp_tac ss 1))
                val _ = cache := Termtab.update (goal,proved) (!cache)
            in proved end)
      in eliminate th fact end
    val key_div = memoize (fn t => check (HOLogic.mk_eq
      (HOLogic.mk_binop @{const_name divide} (num t,num 10),num (t div 10))))
    val key_mod = memoize (fn t => check (HOLogic.mk_eq
      (HOLogic.mk_binop @{const_name modulo} (num t,num 100),num (t mod 100))))
    val equality = memoize (fn k => check (HOLogic.mk_not
      (HOLogic.mk_eq (num (k div 100),num (k mod 100)))))
    fun exact goal rule =
      Thm.instantiate_beta (Thm.match (Thm.cterm_of ctxt (Thm.concl_of rule), goal)) rule
    fun member_cert xs v goal =
      let fun loop [] _ = error "Missing successor triple"
            | loop (x::rest) prop =
                if x = v then exact prop @{thm mem_here}
                else let val rule = exact prop @{thm mem_there}
                     in eliminate rule (loop rest (Thm.cprem_of rule 1)) end
      in loop xs goal end
    fun ball [] _ goal = exact goal @{thm ball_nil}
      | ball (x::xs) f goal =
          let val rule = exact goal @{thm ball_cons}
              val th = eliminate rule (f x (Thm.cprem_of rule 1))
          in eliminate th (ball xs f (Thm.cprem_of th 1)) end
    fun out grow t c = if grow then (2*t+c) mod 1000 else Guard_Generation.ng t c
    fun prove_overlap grow dest t p goal =
      let val a = if grow then p div 10 else p mod 100
          val b = if grow then t mod 100 else t div 10
      in if a <> b then
           let val rule = if grow then @{thm gr_pair_skip} else @{thm ng_pair_skip}
               val fa = if grow then key_div p else key_mod p
               val fb = if grow then key_mod t else key_div t
           in exact goal (apply_facts rule [fa,fb,equality (100*a+b)]) end
         else
           let val rule = if grow then @{thm gr_pair_hit} else @{thm ng_pair_hit}
               val bit = if grow then p mod 10 div 5 else p div 500
               val v = out grow t bit
               val output = get_step grow t bit v RS @{thm conjunct2}
               val th = exact goal (apply_facts rule [get_inlet grow p,output])
           in eliminate th (member_cert dest v (Thm.cprem_of th 1)) end
      end
    fun multi grow prev src dest goal =
      let fun one t g =
            let val rule = exact g @{thm conjI}
                val th = eliminate rule (hd (parts t))
            in eliminate th (ball prev (prove_overlap grow dest t) (Thm.cprem_of th 1)) end
      in ball src one goal end
    fun edge grow src dest rule =
      let fun result t bit g =
            let val v = out grow t bit
                val r = exact g (consume @{thm edge_member} (get_step grow t bit v))
            in eliminate r (member_cert dest v (Thm.cprem_of r 1)) end
          fun one t g =
            let val r = exact g (if grow then @{thm conjI3} else @{thm conjI})
                val s = eliminate r (hd (parts t))
                val u = eliminate s (result t 0 (Thm.cprem_of s 1))
            in if grow then eliminate u (result t 1 (Thm.cprem_of u 1)) else u end
      in eliminate rule (ball src one (Thm.cprem_of rule 1)) end
    fun combine grow p t u th tail =
      let val part = (case (p,t,u) of
               ([a],[b],[d]) => eliminate th (singleton grow a b d)
             | _ => eliminate th (timed contextual (fn () => multi grow p t u (Thm.cprem_of th 1))))
      in eliminate part tail end
    fun ng (p,cp) [] [] = (nil_grid,nil_grid,inst @{thm ng_rows_nil} [("prev",cp)] [])
      | ng (p,cp) ((t,ct)::xs) ((u,cu)::ys) =
        let val (g,h,tail) = ng (t,ct) xs ys
            val rule = inst @{thm ng_rows_cons} [("prev",cp),("b",ct),("b'",cu)] [("g",g),("g'",h)]
        in (push ct g,push cu h,combine false p t u rule tail) end
      | ng _ _ _ = error "Unmatched non-growing buckets"
    fun gr 0 [(t,ct)] [(u,cu)] =
          (nil_grid,push cu nil_grid,edge true t u (inst @{thm gr_rows_single} [("b",ct),("b'",cu)] []))
      | gr 1 [(_,ct)] [] = (nil_grid,nil_grid,inst @{thm gr1_rows_single} [("b",ct)] [])
      | gr birth ((t,ct)::(rest as (p,cp)::_)) ((u,cu)::ys) =
        let val (g,h,tail) = gr birth rest ys
            val base = if birth = 0 then @{thm gr_rows_cons2} else @{thm gr1_rows_cons2}
            val rule = inst base [("b0",ct),("b1",cp),("b0'",cu)] [("g",g),("g'",h)]
        in (push cp g,push cu h,combine true p t u rule tail) end
      | gr _ _ _ = error "Unmatched growing buckets"
    fun cells xs = map (fn x => (x,cell x)) xs
    fun prove growing birth src dst =
      let val left = cells src
          val right = cells dst
          val (_,ct) = hd left
          val (_,cu) = hd right
      in if not growing then
           let val (g,h,tail) = ng (hd left) (tl left) (tl right)
               val rule = inst @{thm guard_ng_from_rows} [("b",ct),("b'",cu)] [("g",g),("g'",h)]
           in eliminate (edge false (hd src) (hd dst) rule) tail end
         else
           let val (g,h,tail) = gr birth left (drop birth right)
               val rule = if birth = 0 then head (inst @{thm guard_gr0_from_rows}
                  [("b0",ct)] [("g",g),("g'",h)])
                 else head (head (inst @{thm guard_gr1_from_rows}
                  [("b0",ct),("b0'",cu)] [("g",g),("g'",h)]))
           in eliminate rule tail end
      end
    fun report () = writeln ("Measured carry misses " ^ string_of_int (Inttab.size (!carry)) ^
        " step misses " ^ string_of_int (Inttab.size (!step)) ^ " hits " ^ string_of_int (!hits) ^
        " arithmetic " ^ Time.toString (!arithmetic) ^ " contextual " ^ Time.toString (!contextual))
 in (prove,report) end
end
