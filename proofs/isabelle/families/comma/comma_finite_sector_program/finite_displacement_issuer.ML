(* Bounded arithmetic table issuer. The host proposes integer values only;
   every table entry and the final list_all statement are kernel proofs. *)
structure Comma_Finite_Displacement_Issuer =
struct
  fun issue ctxt {leading,digit,count} =
    let
      val _ = if 1 <= leading andalso leading <= 9 andalso 0 <= digit andalso digit < 10 andalso
          1 <= count andalso count <= 541 then () else error "Finite displacement request outside admitted bounds"
      val nat = HOLogic.mk_number @{typ nat}
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val cterm = Thm.cterm_of ctxt
      fun accumulate 0 _ = []
        | accumulate remaining (i,total) = total :: accumulate (remaining-1)
            (i+1,total + 10*((digit+i*leading) mod 10)+leading)
      val values = accumulate count (0,0)
      val literal = HOLogic.mk_list @{typ nat} (map nat values)
      val displacement = @{term comma_period_displacement} $ nat leading $ nat digit
      val nth = @{term "(!) :: nat list \<Rightarrow> nat \<Rightarrow> nat"} $ literal
      val predicate = Abs ("i",@{typ nat},HOLogic.mk_eq
        (displacement $ Bound 0,nth $ Bound 0))
      fun step i = Drule.infer_instantiate ctxt [( ("j",0),cterm (nat i))]
        @{thm comma_period_displacement_succ} |> Simplifier.full_simplify arithmetic
      val steps = map step (0 upto (count-1))
      val zero = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop
        (HOLogic.mk_eq (displacement $ nat 0,nat 0)))
        (fn _ => simp_tac (arithmetic |> Simplifier.add_simps @{thms comma_period_displacement_def}) 1)
      val context = arithmetic |> Simplifier.add_simps
        (@{thms comma_phase_digit_def nth_Cons'} @ zero :: steps)
      fun prove_item i = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (predicate $ nat i))
        (fn _ => simp_tac context 1)
      val successors = Comma_Selected_List_Conversion.make_successor_cache ctxt count
      val proof = Comma_Selected_List_Conversion.prove_indexed_list_all
        {ctxt=ctxt,predicate=predicate,bound=count,prove_item=prove_item,
         zero_fact= @{thm comma_indexed_all_zero},step_fact= @{thm comma_indexed_all_Suc},
         successor_equation= #equation successors}
      val _ = if null (Thm.hyps_of proof) andalso Thm.nprems_of proof = 0 andalso null (Thm.tpairs_of proof)
        andalso null (Thm_Deps.all_oracles [proof]) andalso not (Thm_Deps.has_skip_proof [proof])
        then () else error "Finite displacement proof is not closed and kernel checked"
    in (literal,proof) end
end
