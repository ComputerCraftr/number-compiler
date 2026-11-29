theory Comma_Symbolic_P5_Entry_Filter
  imports Comma_Symbolic_Future_Candidate_Rows.Comma_M204_Candidate_Rows
    Comma_Symbolic_P5_Fork_Classes.Comma_Symbolic_P5_Fork_Classes
    Comma_Symbolic_B32_Dyadic.Comma_Symbolic_B32_First_Stop
begin

text \<open>These finite typed stop rows are a diagnostic proposal. The theorem
below authenticates their graph filter; the physical source-action equality
remains an explicit premise.\<close>

definition comma_p5_entry_proposed_stops :: "comma_guarded_decade list" where
  "comma_p5_entry_proposed_stops =
    [Comma_Guarded_Stop 3 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 3 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 8),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 0 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 19 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 9),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 9),
     Comma_Guarded_Stop 3 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 4 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 3 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 2 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 13 (Comma_Terminal_Fork 3),
     Comma_Guarded_Stop 2 (Comma_Terminal_Fork 3),
     Comma_Guarded_Stop 4 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 6 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 6 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 9),
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 8),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 2 (Comma_Terminal_Fork 6),
     Comma_Guarded_Stop 3 (Comma_Terminal_Fork 6),
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 6 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 3 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 3 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 4 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 8),
     Comma_Guarded_Stop 12 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 2 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 6),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 6),
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 9),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 8),
     Comma_Guarded_Stop 3 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 8 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 3 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 6),
     Comma_Guarded_Stop 6 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 4 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 2 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 9),
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 3 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 8),
     Comma_Guarded_Stop 3 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 2 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 0 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 4),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 6),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 9),
     Comma_Guarded_Stop 5 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 2 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 19 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 3),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 2),
     Comma_Guarded_Stop 0 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 1 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 6 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 5),
     Comma_Guarded_Stop 3 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 0 (Comma_Terminal_Fork 7),
     Comma_Guarded_Stop 13 (Comma_Terminal_Fork 3),
     Comma_Guarded_Stop 1 Comma_Terminal_Landmine,
     Comma_Guarded_Stop 2 (Comma_Terminal_Fork 9)]"

definition comma_p5_stop_has_live_child :: "comma_guarded_decade \<Rightarrow> bool" where
  "comma_p5_stop_has_live_child action \<longleftrightarrow>
    (case action of Comma_Guarded_Stop n (Comma_Terminal_Fork a) \<Rightarrow>
      (\<exists>cid. (comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_N,a,(5+n) mod 924) = Some cid \<or>
        comma_symbolic_future_class comma_m204_candidate_nodes comma_m204_candidate_roots
        (Comma_Z,a,(5+n) mod 924) = Some cid) \<and> cid \<in> set comma_m204_graph_live)
    | _ \<Rightarrow> False)"

lemma comma_p5_two_slot_membership:
  "(\<exists>cid::nat. (cid = left \<or> cid = right) \<and> P cid) \<longleftrightarrow> (P left \<or> P right)"
  "(\<exists>cid::nat. (left = cid \<or> cid = right) \<and> P cid) \<longleftrightarrow> (P left \<or> P right)"
  "(\<exists>cid::nat. (cid = left \<or> right = cid) \<and> P cid) \<longleftrightarrow> (P left \<or> P right)"
  "(\<exists>cid::nat. (left = cid \<or> right = cid) \<and> P cid) \<longleftrightarrow> (P left \<or> P right)"
  by blast+

local_setup \<open>fn lthy =>
  Comma_Proof_Profile.semantic_scope "Comma_Symbolic_P5_Entry_Filter"
    "future" NONE NONE "p5-typed-stop-filter" (fn parent =>
  let
    val ctxt = Local_Theory.target_of lthy
    val cterm = Thm.cterm_of ctxt
    fun stage label work = Comma_Proof_Profile.detail_scope
      "Comma_Symbolic_P5_Entry_Filter" "future" NONE parent label (fn _ => work ())
    val stop_list = @{term comma_p5_entry_proposed_stops}
    val proposal = mk_meta_eq @{thm comma_p5_entry_proposed_stops_def}
    val check = @{term comma_p5_stop_has_live_child}
    val nth_stop = @{term "(!) :: comma_guarded_decade list \<Rightarrow> nat \<Rightarrow> comma_guarded_decade"}
    val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
    fun rhs fact = Thm.term_of (Thm.rhs_of fact)
    val stops = HOLogic.dest_list (rhs proposal)
    val _ = if length stops = 91 then () else error "Unexpected P5 stop-table length"

    val slots_context = ctxt |> Simplifier.add_simps
      @{thms comma_p5_stop_has_live_child_def comma_p5_fork_class_paths
        comma_p5_two_slot_membership}
    val word_literal_context = arithmetic |> Simplifier.add_simps
      @{thms comma_m204_dead_words_def list.size nth_Cons' nth_Cons_0 nth_Cons_Suc}
    val word_length = stage "dead-word-length" (fn () =>
      Simplifier.rewrite word_literal_context (cterm @{term "length comma_m204_dead_words"}))
    val _ = if rhs word_length aconv HOLogic.mk_number @{typ nat} 74 then ()
      else error "P5 dead-word vector does not have 74 words"
    val nth_word = @{term "(!) :: nat list \<Rightarrow> nat \<Rightarrow> nat"}
    val words = Comma_Proof_Profile.detail_scope "Comma_Symbolic_P5_Entry_Filter" "future" NONE parent
      "dead-word-receipts" (fn nested => map (fn i =>
        Comma_Proof_Profile.detail_scope "Comma_Symbolic_P5_Entry_Filter" "future" (SOME i) nested
          "dead-word-selector" (fn _ => Simplifier.rewrite word_literal_context
            (cterm (nth_word $ @{term comma_m204_dead_words} $ HOLogic.mk_number @{typ nat} i)))) (0 upto 73))
    val live_context = arithmetic |> Simplifier.add_simps
      (word_length :: words @ @{thms comma_m204_graph_bounded_live_exact comma_future_word_member_def
        bit_iff_odd_drop_bit drop_bit_eq_div odd_iff_mod_2_eq_one
        power_numeral_even power_numeral_odd power_0 power_one_right power_Suc0_right id_apply})
    fun outcome action =
      let
        val slots = Simplifier.rewrite slots_context (cterm (check $ action))
        val live = Simplifier.rewrite live_context (Thm.rhs_of slots)
        val result = Thm.transitive slots live
        val value = rhs result
        val _ = if value = @{term True} orelse value = @{term False} then ()
          else error ("P5 terminal classes did not decide a literal outcome: " ^
            Syntax.string_of_term ctxt value)
      in (action,result) end
    val checks = Comma_Proof_Profile.detail_scope "Comma_Symbolic_P5_Entry_Filter" "future" NONE parent
      "outcome-selection" (fn nested => Termtab.make (map_index (fn (i,action) =>
        Comma_Proof_Profile.detail_scope "Comma_Symbolic_P5_Entry_Filter" "future" (SOME i) nested
          "typed-outcome" (fn _ => outcome action)) (distinct (op aconv) stops)))
    val selected_context = arithmetic |> Simplifier.add_simps
      (proposal :: @{thms nth_Cons'})
    val interval = stage "literal-interval" (fn () =>
      Simplifier.rewrite (arithmetic |> Simplifier.add_simp @{thm upt_rec})
        (cterm @{term "[0..<91] :: nat list"}))
    val coordinates = HOLogic.dest_list (rhs interval)
    val _ = if length coordinates = length stops then () else error "Unexpected P5 coordinate range"
    fun selected coordinate =
      let
        val query = nth_stop $ stop_list $ coordinate
        val projection = Simplifier.rewrite selected_context (cterm query)
        val action = rhs projection
        val outcome = (case Termtab.lookup checks action of SOME fact => fact
          | NONE => error "Unknown P5 indexed typed outcome")
        val predicate = Thm.combination (Thm.reflexive (cterm check)) projection
      in Thm.transitive predicate outcome end
    val receipts = Comma_Proof_Profile.detail_scope "Comma_Symbolic_P5_Entry_Filter" "future" NONE parent
      "nth-receipts" (fn nested => map_index (fn (i,coordinate) =>
        Comma_Proof_Profile.detail_scope "Comma_Symbolic_P5_Entry_Filter" "future" (SOME i) nested
          "nth-selection" (fn _ => selected coordinate)) coordinates)
    val predicate = @{term "\<lambda>x. comma_p5_stop_has_live_child (comma_p5_entry_proposed_stops ! x)"}
    val filter = @{term "filter :: (nat \<Rightarrow> bool) \<Rightarrow> nat list \<Rightarrow> nat list"}
    val query = @{term "filter (\<lambda>x. comma_p5_stop_has_live_child (comma_p5_entry_proposed_stops ! x)) [0..<91]"}
    fun fold_filter [] [] =
          let val request = filter $ predicate $ HOLogic.mk_list @{typ nat} []
          in Conv.rewr_conv (@{thm filter.simps(1)} RS @{thm eq_reflection}) (cterm request) end
      | fold_filter (head::tail) (head_receipt::tail_receipts) =
          let
            val tail_eq = fold_filter tail tail_receipts
            val request = filter $ predicate $ HOLogic.mk_list @{typ nat} (head::tail)
            val unfold = Conv.rewr_conv (@{thm filter.simps(2)} RS @{thm eq_reflection}) (cterm request)
            val selected = Simplifier.rewrite
              (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
                [head_receipt,@{thm if_True},@{thm if_False}]) (Thm.rhs_of unfold)
            val suffix = Simplifier.rewrite
              (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp tail_eq) (Thm.rhs_of selected)
          in Thm.transitive unfold (Thm.transitive selected suffix) end
      | fold_filter _ _ = error "P5 filter coordinate receipts have a different length"
    val checked = stage "literal-filter-fold" (fn () =>
      let
        val literal_query = Thm.combination
          (Thm.combination (Thm.reflexive (cterm filter)) (Thm.reflexive (cterm predicate))) interval
        val folded = fold_filter coordinates receipts
      in Thm.transitive literal_query folded end)
    val _ = if Thm.term_of (Thm.lhs_of checked) aconv query andalso
      rhs checked aconv @{term "[3,34,75] :: nat list"}
      then () else error "P5 checked typed stop filter has a different result"
    val (_,next_lthy) = Local_Theory.note ((Binding.name "comma_p5_typed_stop_filter",[]),
      [checked RS @{thm meta_eq_to_obj_eq}]) lthy
  in next_lthy end)
\<close>

theorem comma_p5_source_action_filter:
  assumes source: "\<And>x. x < 91 \<Longrightarrow> comma_guarded_source_action 5 (comma_offset_orbit x) 5 =
    comma_p5_entry_proposed_stops ! x"
  shows "filter (\<lambda>x. comma_p5_stop_has_live_child
    (comma_guarded_source_action 5 (comma_offset_orbit x) 5)) [0..<91] = [3,34,75]"
proof -
  have same: "filter (\<lambda>x. comma_p5_stop_has_live_child
      (comma_guarded_source_action 5 (comma_offset_orbit x) 5)) [0..<91] =
      filter (\<lambda>x. comma_p5_stop_has_live_child (comma_p5_entry_proposed_stops ! x)) [0..<91]"
  proof (rule filter_cong[OF refl])
    fix x
    assume member: "x \<in> set [0..<91]"
    have bound: "x < 91" using member by simp
    show "comma_p5_stop_has_live_child (comma_guarded_source_action 5 (comma_offset_orbit x) 5) =
        comma_p5_stop_has_live_child (comma_p5_entry_proposed_stops ! x)"
      by (simp only: source[OF bound])
  qed
  show ?thesis by (rule trans[OF same comma_p5_typed_stop_filter])
qed

ML \<open>
  val checked = @{thms comma_p5_two_slot_membership comma_p5_fork_class_paths
    comma_p5_typed_stop_filter comma_p5_source_action_filter};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "P5 typed entry filter" checked;
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "P5 entry filter"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
