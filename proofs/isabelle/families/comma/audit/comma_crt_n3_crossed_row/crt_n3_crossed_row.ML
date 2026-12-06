(* Compose the existing exact physical output, class selection and row. *)
structure Comma_CRT_N3_Crossed_Row =
struct
  structure Row = Comma_CRT_N3_Row_Join
  structure Guard = Comma_CRT_Guarded_Cofactor
  open Row

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val phase = nat 57
      val clock = @{term comma_summary_clock_of} $ phase
      val guard = @{term comma_crt_box} $ Guard.guard [2,1,2,4]
      val operands = @{thms comma_crt_ordered_n3_crossed_57}
      val outputs = @{thms comma_crt_n3_crossed_outputs}
      val recorded = @{thms comma_future_dead_scoped_1905}
      val _ = if length operands = 3 andalso length outputs = 6 andalso length recorded = 3 then ()
        else error "Shifted N3 future row requires complete checked receipts"
      fun exact label context proposition facts =
        Goal.prove context [] [] (HOLogic.mk_Trueprop proposition)
          (fn _ => simp_tac (context |> Simplifier.add_simps facts) 1 THEN
            (fn st => if Thm.nprems_of st = 0 then Seq.single st
             else error (label ^ ": " ^
                Syntax.string_of_term context (Thm.term_of (Thm.cprem_of st 1)))))
      val inside = exact "shifted N3 source guard" (ctxt |> Simplifier.add_simps
        @{thms comma_summary_clock_of_def comma_crt_box_def comma_crt_all_four
          comma_crt_axis_def nth_Cons'})
        (HOLogic.mk_mem (clock,guard)) []
      fun apply_at fact = Drule.infer_instantiate ctxt
        [(("crt_clock",0),Thm.cterm_of ctxt clock)] fact OF [inside]
      val (parent,north,zero) =
        (case map apply_at operands of [p,n,z] => (p,n,z)
          | _ => error "Shifted N3 future row has the wrong operand arity")
      val (cid,n,z) = (selected parent,selected north,selected zero)
      val (class_reader,reader_def,updated) =
        define_class_reader "comma_crt_n3_crossed_class_reader" 7
          (reader parent,reader north,reader zero) lthy
      val context = Local_Theory.target_of updated
      val shallow = put_simpset HOL_basic_ss context |> Simplifier.add_simps
        @{thms if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
          num.simps simp_thms comma_boundary_kind.distinct}
      val output = nth outputs 3
      val (output_at,response) = equality output
      val output_reader = (case Term.strip_comb output_at of
          (fnc,[summary,controls,kind,digit,where_at]) =>
            if fnc aconv @{term comma_crt_source_output_reader} andalso
                kind aconv @{term Comma_N} andalso digit aconv nat 3 andalso where_at aconv clock
            then fnc $ summary $ controls else error "Shifted N3 output has a foreign source"
        | _ => error "Shifted N3 output has the wrong reader type")
      val printed_label = snd (equality (hd recorded))
      val normalize_response = exact "shifted N3 output label" context
        (HOLogic.mk_eq (response,printed_label)) []
      val physical = @{thm trans} OF [output,normalize_response]
      val rows = row_term (hd recorded)
      val slots = @{thm comma_crt_n3_checked_slots} OF [nth recorded 1]
      fun source_read kind digit fact =
        let val (_,time) = Term.dest_comb (fst (equality fact))
          val wanted = HOLogic.mk_eq (class_reader $ kind $ nat digit $ time,snd (equality fact))
        in exact "shifted N3 selected class" shallow wanted [reader_def,fact] end
      val bindings = [("rows",rows),("class_reader",class_reader),("output_reader",output_reader),
        ("p",phase),("cid",cid),("h",@{term "1 :: nat"}),("a",nat 7),("n",n),("z",z)]
      val rule = Drule.infer_instantiate context
        (map (fn (key,value) => ((key,0),Thm.cterm_of context value)) bindings)
        @{thm comma_crt_n3_shifted_fork_row}
      val normalizer = put_simpset HOL_basic_ss context |>
        Simplifier.add_simp @{thm comma_crt_n3_crossed_shift_one}
      val facts = [source_read @{term Comma_N} 3 parent,physical,hd recorded,
        source_read @{term Comma_N} 7 north,source_read @{term Comma_Z} 7 zero,slots]
      fun discharge (index,fact) remaining =
        let
          val expected = Thm.term_of (Thm.cprem_of remaining 1)
          val received = Simplifier.simplify normalizer fact
          val checked =
            if expected aconv Thm.concl_of received then received
            else if index = 3 orelse index = 4 then
              Goal.prove context [] [] expected (fn {context,...} =>
                let val scalar = put_simpset HOL_basic_ss context |>
                  Simplifier.add_simps [received,@{thm of_nat_numeral},
                    @{thm of_nat_1},@{thm comma_crt_n3_crossed_shift_one}]
                in SOLVED' (simp_tac scalar) 1 end)
            else error ("Shifted N3 receipt does not discharge premise " ^
              Int.toString (index+1))
        in Thm.implies_elim remaining checked end
      val result = fold_index discharge facts (Simplifier.simplify normalizer rule)
    in #2 (Local_Theory.note ((Binding.name "comma_crt_n3_crossed_class_row",[]),[result]) updated) end
end
