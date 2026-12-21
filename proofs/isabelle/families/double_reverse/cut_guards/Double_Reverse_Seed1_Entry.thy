theory Double_Reverse_Seed1_Entry
  imports Double_Reverse_Guard_Rules
begin

text \<open>Literal seed entry through paired base-1000 transitions. The retained
blocks are computed inside HOL from the seed, with no imported certificate.
This theorem supplies only the entry. A cut-109 periodic readout additionally
requires the concrete near and far guards, their closure, and width premises.\<close>

fun seed1_pair_blocks :: "nat \<Rightarrow> nat list" where
  "seed1_pair_blocks 0 = [1]"
| "seed1_pair_blocks (Suc k) = e_rev3 0 (m_rev3 0 (seed1_pair_blocks k) []) []"

lemma seed1_pair_blocks_sound:
  "list_all (\<lambda>b. b < 1000) (seed1_pair_blocks k) \<and>
   reflected_pad_equiv (decode_b3_list (seed1_pair_blocks k))
     (reflected_me_word 2 (2 * k) [1])"
proof (induction k)
  case 0
  then show ?case using pad_init_one by simp
next
  case (Suc k)
  show ?case using pad_pair_step[OF Suc.IH, of
      "m_rev3 0 (seed1_pair_blocks k) []"
      "e_rev3 0 (m_rev3 0 (seed1_pair_blocks k) []) []"] by simp
qed

lemma seed1_tick_2224_entry:
  "list_all (\<lambda>b. b < 1000) (seed1_pair_blocks 1112) \<and>
   reflected_pad_equiv (decode_b3_list (seed1_pair_blocks 1112))
     (reflected_me_word 2 2224 [1])"
  using seed1_pair_blocks_sound[of 1112] by simp

lemma seed1_tick_2223_semantic_entry:
  "list_all (\<lambda>b. b < 1000)
      (m_rev3 0 (seed1_pair_blocks 1111) []) \<and>
    reflected_pad_equiv
      (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))
      (reflected_me_word 2 2223 [1])"
  using pad_even_step[OF seed1_pair_blocks_sound[of 1111] _ refl] by simp

text \<open>Each checkpoint is derived by kernel simplification from the previous
checkpoint. The ML calculation only proposes the next literal blocks.\<close>


lemma seed1_half_link:
  "seed1_pair_blocks 1111 = bs \<Longrightarrow> m_rev3 0 bs [] = mid \<Longrightarrow>
    m_rev3 0 (seed1_pair_blocks 1111) [] = mid"
  by simp

lemma seed1_link:
  "seed1_pair_blocks k = bs \<Longrightarrow> m_rev3 0 bs [] = mid \<Longrightarrow>
    e_rev3 0 mid [] = nxt \<Longrightarrow> n = Suc k \<Longrightarrow> seed1_pair_blocks n = nxt"
  by simp

local_setup \<open>fn lthy =>
  let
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
      let val prop = eq (@{term seed1_pair_blocks} $ numeral k) (list blocks)
          val sn = certify (eq (numeral k) (@{term Suc} $ numeral (k-1))) []
      in apply_rule @{thm seed1_link} prop [previous, mth, eth, sn] end
    val before_half = Unsynchronized.ref (NONE: thm option)
    val half_step = Unsynchronized.ref (NONE: thm option)
    val started = Time.now ()
    fun loop k blocks previous =
      if k > 1112 then previous
      else let val (m, mth) = row false blocks
               val (nxt, eth) = row true m
               val th = prove k nxt previous mth eth
               val _ = if k = 1112 then
                 (before_half := SOME previous;
                  half_step := SOME (consume (consume @{thm seed1_half_link} previous) mth))
                 else ()
           in loop (k + 1) nxt th end
    val initial = certify (eq (@{term seed1_pair_blocks} $ numeral 0) (list [1])) @{thms seed1_pair_blocks.simps}
    val result = loop 1 [1] initial
    val _ = writeln ("Seed 1112-pair kernel checkpoint: " ^ Time.toString (Time.- (Time.now (), started)))
    val _ = if null (Thm_Deps.all_oracles [result]) andalso
      not (Thm_Deps.has_skip_proof [result]) then ()
      else error "Seed checkpoint depends on an oracle or skipped proof"
    val _ = writeln ("Distinct M and E block cases: " ^ string_of_int (Inttab.size (!m_rules)) ^
      " / " ^ string_of_int (Inttab.size (!e_rules)))
    val half = the (!half_step)
    val _ = if null (Thm_Deps.all_oracles [half]) andalso not (Thm_Deps.has_skip_proof [half])
      then () else error "Seed half-step depends on an oracle or skipped proof"
    val (_, lthy0) = Local_Theory.note ((@{binding seed1_tick_2222_literal}, []), [the (!before_half)]) lthy
    val (_, lthy1) = Local_Theory.note ((@{binding seed1_tick_2223_half_step}, []), [half]) lthy0
    val (_, lthy') = Local_Theory.note ((@{binding seed1_tick_2224_literal}, []), [result]) lthy1
  in lthy' end
\<close>

text \<open>The semantic seed rows bind to the computed entry blocks once the
odd row is known to be nonempty and its last digit differs from five. Those
two endpoint obligations must be checked before this bridge can be used.\<close>

lemma seed1_physical_entry_from_endpoints:
  assumes ne: "reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) []))) \<noteq> []"
    and endpoint: "last (reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))) \<noteq> 5"
  shows "reflected_strip ((reflected_physical_word 2 ^^ 2223) [1]) =
      reflected_strip (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))"
    and "rev ((reflected_physical_word 2 ^^ 2224) [1]) =
      reflected_strip (decode_b3_list (seed1_pair_blocks 1112))"
proof -
  have q: "reflected_pad_equiv
      (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))
      (reflected_me_word 2 (Suc (2 * 1111)) [1])"
    using seed1_tick_2223_semantic_entry by simp
  have p: "reflected_pad_equiv (decode_b3_list (seed1_pair_blocks 1112))
      (reflected_me_word 2 (2 * Suc 1111) [1])"
    using seed1_tick_2224_entry by simp
  show "reflected_strip ((reflected_physical_word 2 ^^ 2223) [1]) =
      reflected_strip (decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))"
    using anchor_from_pad_equiv(1)[OF q p ne endpoint] by simp
  show "rev ((reflected_physical_word 2 ^^ 2224) [1]) =
      reflected_strip (decode_b3_list (seed1_pair_blocks 1112))"
    using anchor_from_pad_equiv(2)[OF q p ne endpoint] by simp
qed

lemma strip_tail_four:
  "reflected_strip (xs @ [4, 0, 0]) \<noteq> [] \<and>
   last (reflected_strip (xs @ [4, 0, 0])) = 4"
proof -
  have high: "reflected_trim_high (xs @ [4, 0, 0]) = xs @ [4]"
    by (simp add: reflected_trim_high_def)
  have ne: "reflected_trim_low (xs @ [4]) \<noteq> []"
    by (auto simp: reflected_trim_low_def dropWhile_eq_Nil_conv)
  show ?thesis using ne reflected_trim_low_last[OF ne]
    by (simp add: reflected_strip_def high)
qed

lemma seed1_odd_strip_endpoints:
  "reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) []))) \<noteq> [] \<and>
   last (reflected_strip (decode_b3_list
      (rev (m_rev3 0 (seed1_pair_blocks 1111) [])))) \<noteq> 5"
proof -
  have shape: "\<exists>rest. m_rev3 0 (seed1_pair_blocks 1111) [] = 4 # rest"
    by (subst seed1_tick_2223_half_step, rule exI, rule refl)
  then obtain rest where eq: "m_rev3 0 (seed1_pair_blocks 1111) [] = 4 # rest" by blast
  have decoded: "decode_b3_list (rev (m_rev3 0 (seed1_pair_blocks 1111) [])) =
      decode_b3_list (rev rest) @ [4, 0, 0]"
    by (simp add: eq decode_b3_list_append decode_b3_list_def decode_b3_def)
  show ?thesis using strip_tail_four[of "decode_b3_list (rev rest)"]
    by (simp only: decoded; auto)
qed

corollary seed1_physical_entry:
  "rev ((reflected_physical_word 2 ^^ 2224) [1]) =
      reflected_strip (decode_b3_list (seed1_pair_blocks 1112))"
  using seed1_physical_entry_from_endpoints(2) seed1_odd_strip_endpoints by blast

ML \<open>
  val checked = @{thms seed1_pair_blocks_sound seed1_tick_2224_entry seed1_tick_2222_literal seed1_tick_2224_literal seed1_tick_2223_half_step
    seed1_tick_2223_semantic_entry seed1_physical_entry_from_endpoints
    strip_tail_four seed1_odd_strip_endpoints seed1_physical_entry};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Seed entry theorem depends on an oracle or skipped proof";
\<close>

end
