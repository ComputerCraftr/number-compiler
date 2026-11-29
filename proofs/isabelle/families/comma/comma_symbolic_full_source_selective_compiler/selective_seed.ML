structure Comma_Full_Selective_Seed =
struct
  fun publish session cid bad_fact lthy =
    Comma_Proof_Profile.semantic_scope session "full-source-row" (SOME cid) NONE "guarded-row" (fn parent =>
  let
    val ctxt = Local_Theory.target_of lthy
    fun scoped stage work = Comma_Proof_Profile.detail_scope session "full-source-row"
      (SOME cid) parent stage (fn _ => work ())
    val _ = if 0 <= cid andalso cid < 46 then () else error "invalid selective source class"
    val binding = nth @{thms comma_guarded_source_programs} cid
    val (source, bound) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of binding))
    val zero = HOLogic.mk_number @{typ nat} 0
    val _ = if source aconv (@{term comma_semantic_phase_program_for_class} $ HOLogic.mk_number @{typ nat} cid)
      then () else error "source binding changed class"
    val program = (case bound of Const (name,_) $ p =>
      if name = @{const_name Some} then p else error "source program is not Some"
      | _ => error "source program is not literal")
    val builder = Comma_Boundary_Raw_Row.make ctxt session cid parent
    val bad_atom = nth @{thms comma_guarded_bad_atom_programs} cid
    val (bad_head,bad_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of bad_fact))
    val (bad_rows,bad_source) = (case bad_args of [rows,source] => (rows,source)
      | _ => error "selective bad seed has foreign shape")
    val expected = @{term comma_guarded_bad_rows} $ (@{term comma_guarded_decade_atom} $
      HOLogic.mk_number @{typ nat} cid)
    val _ = if bad_head = @{term comma_guarded_phase_equiv} andalso bad_source aconv expected andalso
      null (Thm.hyps_of bad_fact) andalso Thm.nprems_of bad_fact = 0 andalso
      null (Thm.tpairs_of bad_fact) then () else error "selective bad seed changed class or is conditional"
    val _ = ignore (HOLogic.dest_list bad_rows)
    val (atom_left,atom_right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of bad_atom))
    val target = @{term comma_guarded_bad_round_rows} $ program $ zero $ @{term "mask 924 :: nat"}
    val _ = if atom_left aconv expected andalso atom_right aconv target then ()
      else error "selective source program, shift, or support disagrees with bad seed"
    val bad_receipt = Conv.fconv_rule
      (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt |>
        Simplifier.add_simp (bad_atom RS @{thm eq_reflection}))) bad_fact
    val guards = #guards builder
    val or_head = Term.head_of @{term "a OR b :: nat"}
    val or_proc = Simplifier.make_simproc ctxt
      {name="comma_selective_source_or",kind=Simplifier.Simproc,
       lhss=[@{term "a OR b :: nat"} |> Term.map_aterms
         (fn Free (name,typ) => Var ((name,0),typ) | t => t)],
       proc=fn _ => fn _ => fn ct =>
         (case strip_comb (Thm.term_of ct) of
           (head,[a,b]) => if head = or_head andalso
              is_some (try HOLogic.dest_number a) andalso is_some (try HOLogic.dest_number b)
             then SOME (#theorem (#mask_or guards a b)) else NONE
         | _ => NONE),identifier=[]}
    val full = Thm.transitive (Thm.symmetric (mk_meta_eq @{thm comma_guard_full_phase}))
      (#guard guards 1 0 0)
    val support_request = @{term "comma_stop_support :: (nat \<times> comma_guarded_decade) list \<Rightarrow> nat"} $ bad_rows
    val support_context = Comma_Entry_Arithmetic.natural_context ctxt |>
      Simplifier.add_proc or_proc |> Simplifier.add_simps
        @{thms comma_stop_support_def comma_bad_support_def comma_source_support_union.simps
          list.map fst_conv numeral_xor_num xor_num.simps option.case option.map} |>
      Simplifier.add_simp full
    val support_eq = scoped "stop-support" (fn () =>
      Simplifier.rewrite support_context (Thm.cterm_of ctxt support_request))
    val support = Thm.term_of (Thm.rhs_of support_eq)
    val (typ,_) = HOLogic.dest_number support
    val _ = if typ = @{typ nat} then () else error "stop support is not a closed natural"
    val _ = Output.physical_stderr ("selective source support certified class=" ^ Int.toString cid ^ "\n")
    val raw = scoped "stop-source-extraction" (fn () => #issue builder program zero support)
    val mapping = @{term "map (\<lambda>(guard,out). (guard,comma_guard_round_result out)) :: (nat \<times> comma_round_result) list \<Rightarrow> (nat \<times> comma_guarded_decade) list"}
    val map_eq = Thm.combination (Thm.reflexive (Thm.cterm_of ctxt mapping))
      (raw RS @{thm eq_reflection})
    val source = @{term comma_guarded_full_round_rows} $ program $ zero $ support
    val unfold = Simplifier.rewrite
      (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp @{thm comma_guarded_full_round_rows_def})
      (Thm.cterm_of ctxt source)
    val atom = Thm.transitive unfold map_eq RS @{thm meta_eq_to_obj_eq}
    val terminal = Comma_Entry_Arithmetic.signed_context ctxt |> Simplifier.add_simps
      @{thms comma_guard_round_result_phase[where phase=0] comma_decade_decode.simps
        comma_decade_root_admitted_def comma_finite_position.case comma_decade_state.case
        comma_phase_classify_decade_control.simps comma_guard_class_result.simps
        comma_offset_orbit_def comma_digit_orbit_sum_def power2_eq_square}
    val lists = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
      @{thms list.map case_prod_conv}
    val mapped = Conv.fconv_rule (Simplifier.rewrite lists) atom
    fun classify ct =
      (case Term.head_of (Thm.term_of ct) of
        Const (name,_) => if name = @{const_name comma_guard_round_result}
          then Simplifier.rewrite terminal ct else Conv.all_conv ct
      | _ => Conv.all_conv ct)
    val result = scoped "stop-classification" (fn () =>
      Conv.fconv_rule (Conv.bottom_conv (K classify) ctxt) mapped)
    val (left,right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of result))
    val _ = if left aconv source andalso
      null (Thm.hyps_of result) andalso Thm.nprems_of result = 0 andalso
      null (Thm.tpairs_of result) then () else error "full source atom request changed"
    fun valid cell =
      let
        val (mask,out) = HOLogic.dest_prod cell
        val (typ,n) = HOLogic.dest_number mask
        val _ = if typ = @{typ nat} andalso n > 0 andalso n < Integer.pow 924 2
          then () else error "invalid full source guard"
      in case strip_comb out of
        (Const (name,_),[elapsed,terminal]) =>
          if name = @{const_name Comma_Guarded_Stop} andalso
            fst (HOLogic.dest_number elapsed) = @{typ nat} then
            (case strip_comb terminal of
              (Const (kind,_),[]) => if kind = @{const_name Comma_Terminal_Landmine} then ()
                else error "bad terminal"
            | (Const (kind,_),[digit]) => if kind = @{const_name Comma_Terminal_Fork} andalso
                fst (HOLogic.dest_number digit) = @{typ nat} then () else error "bad fork"
            | _ => error "nonliteral terminal")
          else error "bad stop result"
      | _ => error "complementary support produced a non-Stop result" end
    val cells = HOLogic.dest_list right
    val _ = List.app valid cells
    val _ = Output.physical_stderr ("selective source class=" ^ Int.toString cid ^ " entries=" ^ Int.toString (length cells) ^
      " " ^ #counts builder () ^ "\n")
    val lifted_support = Thm.combination
      (Thm.reflexive (Thm.cterm_of ctxt (@{term comma_guarded_full_round_rows} $ program $ zero))) support_eq
    val selective = Thm.transitive lifted_support (result RS @{thm eq_reflection}) RS @{thm meta_eq_to_obj_eq}
    val stop_receipt = @{thm comma_source_phase_sym} OF
      [@{thm comma_source_phase_from_eq} OF [selective]]
    val combined = @{thm comma_full_round_from_bad_and_stop} OF [bad_receipt,stop_receipt]
    val atom_prop = HOLogic.mk_Trueprop (HOLogic.mk_eq
      (@{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} cid,
       @{term comma_guarded_full_round_rows} $ program $ zero $ @{term "mask 924 :: nat"}))
    val atom_eq = scoped "atom-alignment" (fn () =>
      Goal.prove ctxt [] [] atom_prop (fn {context,...} =>
        simp_tac (context |> put_simpset HOL_basic_ss |> Simplifier.add_simps
          [@{thm comma_guarded_decade_atom_def}, @{thm comma_guarded_full_round_rows_def},
            @{thm option.case(2)},binding]) 1))
    val atom_relation = @{thm comma_source_phase_sym} OF [@{thm comma_source_phase_from_eq} OF [atom_eq]]
    val final = scoped "stop-recombination" (fn () =>
      @{thm comma_source_phase_trans} OF [combined,atom_relation])
    val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of final))
    val _ = if head = @{term comma_guarded_phase_equiv} andalso length args = 2 andalso
      nth args 1 aconv (@{term comma_guarded_decade_atom} $ HOLogic.mk_number @{typ nat} cid) andalso
      null (Thm.hyps_of final) andalso Thm.nprems_of final = 0 andalso null (Thm.tpairs_of final)
      then () else error "selective full seed changed its exact atom request"
    val (_,lthy') = Local_Theory.note
      ((Binding.name ("comma_guarded_full_selective_" ^ Int.toString cid),[]),[final]) lthy
  in lthy' end)
end
