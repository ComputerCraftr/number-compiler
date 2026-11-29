theory Comma_M204_Candidate_Word_Batch
  imports Comma_Symbolic_Future_Candidate.Comma_M204_Rankfree_Candidate
    Comma_Symbolic_Future_Word_Elimination.Comma_Future_Word_Elimination
begin

text \<open>Reusable proof-producing bounded block issuance. Integer arithmetic
below proposes only concrete intermediate words; the kernel checks every
selected graph row and every word transition before a receipt is returned.\<close>

ML \<open>
structure Comma_M204_Word_Blocks =
struct
  val rows = Vector.fromList Comma_M204_Rankfree_Graph_Proposal.children
  val order = Comma_M204_Rankfree_Graph_Proposal.dead_elimination
  val start_mask =
    (case IntInf.fromString Comma_M204_Rankfree_Graph_Proposal.dead_bits_decimal of
      SOME value => value | NONE => error "Malformed proposed dead mask")
  val word_modulus = IntInf.pow (2, 64)
  val numeric_terms = Unsynchronized.ref (Symtab.empty: term Symtab.table)
  val detailed_operations = Unsynchronized.ref true

  fun numeral ctxt value =
    let val text = IntInf.toString value in
      (case Symtab.lookup (!numeric_terms) text of
        SOME term => term
      | NONE =>
          let
            val term = Syntax.read_term ctxt (text ^ " :: nat")
            val _ = numeric_terms := Symtab.update (text,term) (!numeric_terms)
          in term end)
    end

  fun word_terms ctxt mask =
    let
      fun word i = IntInf.mod (IntInf.div (mask, IntInf.pow (2,64*i)), word_modulus)
    in HOLogic.mk_list @{typ nat} (map (numeral ctxt o word) (0 upto 73)) end

  fun transition mask q =
    let
      val place = IntInf.pow (2,q)
      val _ = if IntInf.mod (IntInf.div (mask,place),2) = 1 then ()
        else error "Proposed deletion is not present"
      val children = Vector.sub (rows,q)
      val _ = if forall (fn r => IntInf.mod (IntInf.div (mask,IntInf.pow (2,r)),2) = 0) children
        then () else error "Proposed deletion has a remaining successor"
    in IntInf.- (mask,place) end

  fun issue ctxt input_mask ids =
    let
      val (table, size, lookup) =
        (case !Comma_M204_Graph_Lookup.state of
          SOME handle_data => handle_data
        | NONE => error "Published candidate graph lookup is unavailable")
      val _ = if table aconv @{term comma_m204_graph_rows} then ()
        else error "Candidate graph lookup handle names a different table"
      val result_mask = fold (fn q => fn mask => transition mask q) ids input_mask
      val before_words = word_terms ctxt input_mask
      val after_words = word_terms ctxt result_mask
      val nodes = HOLogic.mk_list @{typ nat} (map (HOLogic.mk_number @{typ nat}) ids)
      val rhs = Const (@{const_name Some}, @{typ "nat list \<Rightarrow> nat list option"}) $ after_words
      val action = @{term "comma_future_word_check_prefix :: (nat \<Rightarrow> nat list) \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list option"} $
        @{term comma_m204_graph_children} $ before_words $ nodes
      val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (action,rhs))
      val indexed = map (fn q => (q,lookup q RS @{thm meta_eq_to_obj_eq})) (distinct (op =) ids)
      val one_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms One_nat_def}
      val ones = map (Simplifier.full_simplify one_context o #2) (filter (fn (q,_) => q=1) indexed)
      fun word_value mask q = IntInf.mod
        (IntInf.div (mask, IntInf.pow (2,64 * (q div 64))), word_modulus)
      val nat = HOLogic.mk_number @{typ nat}
      val bit = @{term "bit :: nat \<Rightarrow> nat \<Rightarrow> bool"}
      val unset = @{term "unset_bit :: nat \<Rightarrow> nat \<Rightarrow> nat"}
      val scalar = Comma_Entry_Arithmetic.natural_context ctxt
        |> Simplifier.add_simps @{thms bit_iff_odd_drop_bit drop_bit_eq_div odd_iff_mod_2_eq_one
          power_numeral_even power_numeral_odd power_0 power_one_right power_Suc0_right id_apply
          diff_nat_numeral}
      fun prove_small context label proposition =
        let
          val started = Time.now ()
          val _ = if !detailed_operations then Comma_Proof_Profile.report (label ^ " start") else ()
          val expected = HOLogic.mk_Trueprop proposition
          val result = Goal.prove ctxt [] [] expected (fn _ => Simplifier.asm_full_simp_tac context 1)
          val _ = if !detailed_operations then
            Comma_Proof_Profile.report (label ^ " complete elapsed_ms=" ^
              LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (), started))))
            else ()
          val _ = if Thm.prop_of result aconv expected andalso Thm.nprems_of result=0 andalso
              null (Thm.hyps_of result) andalso null (Thm.tpairs_of result)
            then () else error (label ^ " has an unexpected proposition")
        in result end
      fun check_bit mask expected q =
        let
          val test = bit $ numeral ctxt (word_value mask q) $ nat (q mod 64)
          val proposition = if expected then test else HOLogic.mk_not test
        in prove_small scalar ("Candidate word bit q=" ^ Int.toString q) proposition end
      val children_term = @{term comma_m204_graph_children}
      val member_const = @{term "comma_future_word_member :: nat list \<Rightarrow> nat \<Rightarrow> bool"}
      val remove_const = @{term "comma_future_word_remove :: nat list \<Rightarrow> nat \<Rightarrow> nat list"}
      val checker_const = @{term "comma_future_word_check_prefix :: (nat \<Rightarrow> nat list) \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list option"}
      val list_all_const = @{term "list_all :: (nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> bool"}
      fun checker words qs = checker_const $ children_term $ words $
        HOLogic.mk_list @{typ nat} (map nat qs)
      fun issue_steps [] mask =
            let
              val _ = if mask = result_mask then () else error "Candidate word block transition disagrees"
              val empty_action = checker (word_terms ctxt mask) []
            in Conv.rewr_conv (@{thm comma_future_word_check_prefix.simps(1)} RS @{thm eq_reflection})
              (Thm.cterm_of ctxt empty_action) end
        | issue_steps (q :: rest) mask =
            let
              val updated = transition mask q
              val current_words = word_terms ctxt mask
              val next_words = word_terms ctxt updated
              val update = HOLogic.mk_eq
                (unset $ nat (q mod 64) $ numeral ctxt (word_value mask q),
                 numeral ctxt (word_value updated q))
              val present = check_bit mask true q
              val bit_facts = present ::
                map (check_bit mask false) (distinct (op =) (Vector.sub (rows,q)))
              val update_context = scalar |> Simplifier.add_simps
                [present, @{thm comma_future_unset_set_bit_nat}]
              val update_fact = prove_small update_context ("Candidate word deletion q=" ^ Int.toString q) update
              val local_facts = size :: (map #2 indexed @ ones @ update_fact :: bit_facts)
              val variants = map (Simplifier.full_simplify one_context) local_facts
              val local_context = Comma_Entry_Arithmetic.natural_context ctxt
                |> Simplifier.add_simps (local_facts @ variants)
                |> Simplifier.add_simps @{thms comma_m204_graph_children_def
                  comma_future_word_member_def comma_future_word_remove_def
                  list.simps list.size list_update_code comma_future_word_list_update_one
                  comma_future_word_list_update_numeral pred_numeral_simps
                  list_all_Cons_iff list_all_Nil_iff nth_Cons_0 nth_Cons_Suc nth_Cons' option.simps}
              val member_goal = member_const $ current_words $ nat q
              val variable = Free ("candidate_word_child", @{typ nat})
              val predicate = Term.lambda variable (HOLogic.mk_not (member_const $ current_words $ variable))
              val clear_goal = list_all_const $ predicate $ (children_term $ nat q)
              val remove_goal = HOLogic.mk_eq (remove_const $ current_words $ nat q,next_words)
              val member = prove_small local_context ("Candidate word member q=" ^ Int.toString q) member_goal
              val clear = prove_small local_context ("Candidate word children q=" ^ Int.toString q) clear_goal
              val removed = prove_small local_context ("Candidate word update q=" ^ Int.toString q) remove_goal
              val rest_term = HOLogic.mk_list @{typ nat} (map nat rest)
              val rule = Drule.infer_instantiate ctxt
                [(("children",0), Thm.cterm_of ctxt children_term),
                 (("words",0), Thm.cterm_of ctxt current_words),
                 (("q",0), Thm.cterm_of ctxt (nat q)),
                 (("following",0), Thm.cterm_of ctxt next_words),
                 (("rest",0), Thm.cterm_of ctxt rest_term)] @{thm comma_future_word_check_prefix_step}
              val step_fact = fold (fn fact => fn current => Thm.implies_elim current fact)
                [member,clear,removed] rule
              val tail = issue_steps rest updated
            in Thm.transitive (step_fact RS @{thm eq_reflection}) tail end
      val proof = issue_steps ids input_mask RS @{thm meta_eq_to_obj_eq}
      val _ = if Thm.prop_of proof aconv goal andalso Thm.nprems_of proof=0 andalso
          null (Thm.hyps_of proof) andalso null (Thm.tpairs_of proof)
        then () else error "Candidate word block has an unexpected proposition"
    in (proof,result_mask) end

  fun issue_slice ctxt first count =
    let
      val blocks = chop_groups 8 order
      val _ = if first >= 0 andalso count > 0 andalso first + count <= length blocks
        then () else error "Candidate word slice is outside the proposed order"
      val preceding = take (8 * first) order
      val initial_mask = fold (fn q => fn mask => IntInf.- (mask, IntInf.pow (2,q)))
        preceding start_mask
      val selected = take count (drop first blocks)
      val started = Time.now ()
      val _ = detailed_operations := false
      fun issue_one ids (mask, offset, receipts) =
        let
          val _ = if offset mod 16 = 0 then
            Comma_Proof_Profile.report ("M204 word slice: block=" ^ Int.toString (first+offset) ^
              " elapsed_ms=" ^ LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (), started))))
            else ()
          val (receipt, next_mask) = issue ctxt mask ids
        in (next_mask, offset+1, receipt::receipts) end
      val (final_mask, checked_count, reversed) = fold issue_one selected (initial_mask, 0, [])
      val _ = if checked_count = count then () else error "Candidate word slice extent disagrees"
    in (rev reversed, initial_mask, final_mask) end
end
\<close>

ML \<open>tracing "M204 reusable word block: first eight start"\<close>
local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val block = take 8 Comma_M204_Word_Blocks.order
    val proposed_words = Comma_M204_Word_Blocks.word_terms ctxt Comma_M204_Word_Blocks.start_mask
    val actual_words = #2 (HOLogic.dest_eq
      (HOLogic.dest_Trueprop (Thm.prop_of @{thm comma_m204_dead_words_def})))
    val _ = if proposed_words aconv actual_words then ()
      else error "Proposed word block does not start at the published word vector"
    val (receipt, _) = Comma_M204_Word_Blocks.issue ctxt Comma_M204_Word_Blocks.start_mask block
    val (_, lthy') = Local_Theory.note
      ((Binding.name "comma_m204_first_reusable_word_block", []), [receipt]) lthy
  in lthy' end\<close>
ML \<open>
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "M204 reusable word block" @{thms comma_m204_first_reusable_word_block};
  val _ = tracing "M204 reusable word block: first eight complete";
\<close>

end
