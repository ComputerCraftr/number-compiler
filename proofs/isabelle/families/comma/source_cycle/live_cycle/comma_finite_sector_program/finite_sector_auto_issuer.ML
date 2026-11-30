(* Reify one finite sector key into a closed checked program proposition.
   The only host arithmetic selects bounded proposals; every exported field
   is checked by kernel conversion or a proved table theorem. *)
structure Comma_Finite_Sector_Auto_Issuer =
struct
  fun make ctxt =
    let
      val nat = HOLogic.mk_number @{typ nat}
      val cterm = Thm.cterm_of ctxt
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val signed = Comma_Entry_Arithmetic.signed_context ctxt
      fun value field fact =
        let
          val rhs = Thm.term_of (Thm.rhs_of fact)
          val c = Syntax.string_of_term ctxt
          fun bad () =
            let
              val term = c (Thm.term_of (Thm.lhs_of fact)) ^ " = " ^ c rhs
              val plain = term |> YXML.parse_body |> XML.content_of
            in error ("Nonliteral " ^ field ^ " field: " ^
              String.substring (plain,0,Int.min (size plain,750))) end
        in
          (case try HOLogic.dest_number rhs of
            SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then n else bad ()
          | NONE => bad ())
        end
      fun prove context term = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop term)
        (fn _ => simp_tac context 1)
      fun equation left right = HOLogic.mk_eq (left,right)
      val less = @{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"}
      val period_fast = @{term comma_finite_period_fast}
      val width_fast = @{term comma_cycle_length_fast}
      val head_fast = @{term comma_finite_headroom_fast}
      val head = @{term comma_finite_headroom}
      val period = @{term comma_finite_period}
      val width = @{term comma_cycle_length}
      val closed = @{term comma_near_closed_germ}
      val finite_context = arithmetic |> Simplifier.add_simps
        @{thms comma_finite_period_fast_def comma_cycle_length_fast_def nth_Cons'}
      val signed_context = signed |> Simplifier.add_simps
        @{thms comma_finite_headroom_fast_def comma_finite_period_fast_def comma_power_residue_fast_def
          comma_power_table_def comma_compiled_short_period_facts nth_Cons' Num.inc.simps}
      fun residual_step n = Simplifier.simplify arithmetic
        (Drule.infer_instantiate ctxt [(("k",0),cterm (nat n))] @{thm comma_near_residual_count.simps(2)})
      val germ_context = finite_context |> Simplifier.add_simps
        (@{thms comma_near_closed_germ_def comma_near_residual_count.simps(1)} @ map residual_step (0 upto 8))
      fun germ f h =
        let
          val fact = Simplifier.rewrite germ_context (cterm (closed $ nat f $ nat h))
          val (g,_) = HOLogic.dest_prod (Thm.term_of (Thm.rhs_of fact))
          val (_,germ_count) = HOLogic.dest_number g
          val _ = if 0 <= germ_count andalso germ_count <= 540 then () else error "Near germ outside bounded table"
        in (germ_count,fact) end
      fun checked_table f d count =
        let
          val (table,list_proof) = Comma_Finite_Displacement_Issuer.issue ctxt
            {leading=f,digit=d,count=count}
          val displacement = @{term comma_period_displacement} $ nat f $ nat d
          val nth = @{term "(!) :: nat list \<Rightarrow> nat \<Rightarrow> nat"} $ table
          val predicate = Abs ("i",@{typ nat},HOLogic.mk_eq (displacement $ Bound 0,nth $ Bound 0))
          val bounded = HOLogic.mk_all ("i",@{typ nat},HOLogic.mk_imp
            (less $ Bound 0 $ nat count,predicate $ Bound 0))
          val bounded_fact = @{thm comma_indexed_displacement_table_bounded} OF [list_proof]
          val _ = if Thm.prop_of bounded_fact aconv HOLogic.mk_Trueprop (Envir.beta_norm bounded)
            then () else error "Indexed displacement bound changed proposition"
        in (table,bounded_fact) end
      fun inclusive_table fact bound =
        let
          val successor = prove arithmetic (equation (@{term Suc} $ nat bound) (nat (bound+1)))
        in @{thm comma_displacement_bound_le} OF [fact,successor] end
      fun entry_details {phase,leading,delta,offset} =
        let
          val _ = if 0 <= phase andalso phase < 924 andalso 1 <= leading andalso leading <= 9 andalso
            0 <= delta andalso 0 <= offset andalso offset <= 98 then () else error "Invalid Entry sector key"
          val d = offset mod 10
          val hf = Simplifier.rewrite signed_context (cterm (head_fast $ nat leading $ nat phase $ nat delta $ nat offset))
          val h = value "Entry headroom" hf
          val head_fact = prove (arithmetic |> Simplifier.add_simps [@{thm sym} OF [@{thm comma_finite_headroom_fast_correct}],hf])
            (equation (head $ nat leading $ nat phase $ nat delta $ nat offset) (nat h))
          val pf = Simplifier.rewrite finite_context (cterm (period_fast $ nat leading $ nat d))
          val period_value = value "Entry period" pf
          val period_fact = prove (arithmetic |> Simplifier.add_simps [@{thm sym} OF [@{thm comma_finite_period_fast_correct}],pf])
            (equation (period $ nat leading $ nat d) (nat period_value))
          val wf = Simplifier.rewrite finite_context (cterm (width_fast $ nat leading))
          val width_value = value "Entry cycle width" wf
          val width_fact = prove (arithmetic |> Simplifier.add_simps [@{thm sym} OF [@{thm comma_cycle_length_fast_correct}],wf])
            (equation (width $ nat leading) (nat width_value))
          val (g,germ_fact) = germ leading h
          val (entry_table,entry_fact) = checked_table leading d width_value
          val near_digit = (10 - h mod 10) mod 10
          val (near_table,near_fact) = checked_table leading near_digit (g+1)
          val near_inclusive = inclusive_table near_fact g
          val request = @{term comma_entry_program_checked} $ nat phase $ nat leading $ nat delta $ nat offset $
            nat h $ nat period_value $ nat width_value $ nat g $ entry_table $ near_table
          val context = arithmetic |> Simplifier.add_simps
            ([head_fact,period_fact,width_fact,germ_fact,entry_fact,near_inclusive] @
              @{thms comma_entry_program_checked_def list.size})
          val fact = prove context request
          val _ = if Thm.prop_of fact aconv HOLogic.mk_Trueprop request andalso null (Thm.hyps_of fact) andalso
            Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then () else error "Entry program theorem changed"
        in (fact,[head_fact,period_fact,germ_fact]) end
      fun entry key = #1 (entry_details key)
      fun near_details {phase,leading,delta,headroom} =
        let
          val _ = if 0 <= phase andalso phase < 924 andalso 1 <= leading andalso leading <= 9 andalso
            0 <= delta andalso 1 <= headroom andalso headroom <= 540 then () else error "Invalid Near sector key"
          val (g,germ_fact) = germ leading headroom
          val near_digit = (10 - headroom mod 10) mod 10
          val (table,table_fact) = checked_table leading near_digit (g+1)
          val inclusive = inclusive_table table_fact g
          val request = @{term comma_near_program_checked} $ nat leading $ nat headroom $ nat g $ table
          val context = arithmetic |> Simplifier.add_simps
            ([germ_fact,inclusive] @ @{thms comma_near_program_checked_def list.size})
          val fact = prove context request
          val _ = if Thm.prop_of fact aconv HOLogic.mk_Trueprop request andalso null (Thm.hyps_of fact) andalso
            Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then () else error "Near program theorem changed"
        in (fact,germ_fact) end
      fun near key = #1 (near_details key)
    in {entry=entry,near=near,entry_details=entry_details,near_details=near_details} end
end
