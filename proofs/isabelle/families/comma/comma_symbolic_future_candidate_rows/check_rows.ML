structure Comma_M204_Candidate_Rows =
struct
  fun publish parent lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val nat = HOLogic.mk_number @{typ nat}
      val cterm = Thm.cterm_of ctxt
      val count = 4716
      val (table, size, lookup) =
        (case !Comma_M204_Graph_Lookup.state of
          SOME data => data
        | NONE => error "Published graph lookup is unavailable")
      val _ = if table aconv @{term comma_m204_graph_rows} andalso
          Thm.prop_of size aconv @{prop "length comma_m204_graph_rows = 4716"} andalso
          Thm.nprems_of size = 0 andalso null (Thm.hyps_of size) andalso null (Thm.tpairs_of size)
        then () else error "Published graph lookup names a different table or extent"
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val word_literal_context = arithmetic |> Simplifier.add_simps
        @{thms comma_m204_dead_words_def list.size nth_Cons'}
      val word_length = Simplifier.rewrite word_literal_context
        (cterm @{term "length comma_m204_dead_words"})
      val _ = if Thm.term_of (Thm.rhs_of word_length) aconv nat 74 then ()
        else error "Candidate dead word vector has a different extent"
      val words = Vector.tabulate (74, fn index =>
        Simplifier.rewrite word_literal_context
          (cterm (@{term "(!) :: nat list \<Rightarrow> nat \<Rightarrow> nat"}
            $ @{term comma_m204_dead_words} $ nat index)))
      val member = @{term "comma_future_word_member comma_m204_dead_words"}
      val member_context = arithmetic |> Simplifier.add_simps
        (@{thms comma_future_word_member_def bit_iff_odd_drop_bit drop_bit_eq_div
          power_numeral_even power_numeral_odd power_0 power_one_right power_Suc0_right
          id_apply odd_iff_mod_2_eq_one} @ [word_length])
      val membership = Unsynchronized.ref (Inttab.empty: thm Inttab.table)
      fun member_eq index =
        (case Inttab.lookup (!membership) index of
          SOME fact => fact
        | NONE =>
            let
              val word = Vector.sub (words, index div 64)
              val result = Simplifier.rewrite (member_context |> Simplifier.add_simps [word])
                (cterm (member $ nat index))
              val rhs = Thm.term_of (Thm.rhs_of result)
              val _ = if rhs = @{term True} orelse rhs = @{term False} then ()
                else error ("Candidate word membership did not reduce at " ^ Int.toString index ^
                  ": " ^ Syntax.string_of_term ctxt rhs)
              val _ = membership := Inttab.update (index, result) (!membership)
            in result end)
      val live_def = @{thm comma_m204_graph_live_def}
      val live_list = Thm.term_of (Thm.rhs_of live_def)
      val live_ids = HOLogic.dest_list live_list
      fun within_graph value =
        let val (typ, index) = HOLogic.dest_number value
        in if typ = @{typ nat} andalso 0 <= index andalso index < count then index
           else error "Candidate graph contains an out-of-range identifier" end
      fun prove ctxt' goal = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop goal)
        (fn _ => simp_tac ctxt' 1)
      val final_bounded = prove (arithmetic |> Simplifier.add_simps [Vector.sub (words, 73)])
        @{term "comma_m204_dead_words ! 73 < 17592186044416"}
      val live_predicate = @{term "\<lambda>q. q < (4716::nat) \<and>
        \<not> comma_future_word_member comma_m204_dead_words q"}
      val live_facts = map (fn id => prove
        (arithmetic |> Simplifier.add_simps [member_eq (within_graph id)])
        (Envir.beta_norm (live_predicate $ id))) live_ids
      val live_all = Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "candidate live vertices"
        live_predicate live_ids live_facts
      val live_function = @{term "list_all :: (nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> bool"}
        $ live_predicate
      val live_cong = Thm.combination (Thm.reflexive (cterm live_function)) live_def
      val trueprop_cong = Thm.combination (Thm.reflexive (cterm (Term.head_of @{prop True}))) live_cong
      val actual_live = Thm.equal_elim (Thm.symmetric trueprop_cong) live_all
      val row_context = arithmetic |> Simplifier.add_simps
        (@{thms comma_m204_graph_row_ok_def comma_m204_graph_children_def
          comma_future_graph_row_ok.simps} @ [size])
      fun prove_row index =
        let
          val _ = if index mod 256 = 0 then
            Comma_Proof_Profile.report ("M204 graph row closure index=" ^ Int.toString index)
            else ()
          val id = nat index
          val fact = Comma_Selected_List_Conversion.validate_equation
            (@{term "(!) :: nat list list \<Rightarrow> nat \<Rightarrow> nat list"} $ table $ id)
            (lookup index)
          val children = HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact))
          val current = member_eq index
          val bits = map (member_eq o within_graph) children
          val live_rules = if Thm.term_of (Thm.rhs_of current) = @{term False}
            then live_def :: @{thms list.set insert_iff empty_iff} else []
          val row_ctxt = row_context |> Simplifier.add_simps ([fact, current] @ bits @ live_rules)
        in prove row_ctxt (@{term comma_m204_graph_row_ok} $ id) end
      val successors = Comma_Selected_List_Conversion.make_successor_cache ctxt count
      val checked = Comma_Proof_Profile.detail_scope "Comma_Symbolic_Future_Candidate_Rows"
        "future" NONE parent "indexed-graph-certificate"
        (fn _ => Comma_Selected_List_Conversion.prove_indexed_list_all
          {ctxt=ctxt, predicate= @{term comma_m204_graph_row_ok}, bound=count, prove_item=prove_row,
           zero_fact= @{thm comma_indexed_all_zero}, step_fact= @{thm comma_indexed_all_Suc},
           successor_equation= #equation successors})
      val (_, lthy') = Local_Theory.note
        ((Binding.name "comma_m204_checked_candidate_rows", []), [checked]) lthy
      val (_, lthy'') = Local_Theory.note
        ((Binding.name "comma_m204_checked_live_list", []), [actual_live]) lthy'
      val (_, lthy''') = Local_Theory.note
        ((Binding.name "comma_m204_dead_words_extent", []),
          [word_length RS @{thm meta_eq_to_obj_eq}, final_bounded]) lthy''
    in lthy''' end
end
