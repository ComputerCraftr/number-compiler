(* The issuer proposes no boundary or receiver semantics. Every source row,
   receiver level and result is tied to a closed kernel receipt. *)
structure Comma_Boundary_Receiver_Issuer =
struct
  fun make ctxt session =
    let
      val engine = Comma_Sparse_Levels.make_full ctxt session
      val atom_map = @{term "map (\<lambda>(support,outcome). (support,comma_guarded_boundary_atom outcome)) :: (nat \<times> comma_round_result) list \<Rightarrow> comma_guarded_row"}
      val map_context = Comma_Entry_Arithmetic.signed_context ctxt |> Simplifier.add_simps
        @{thms list.map case_prod_conv comma_guarded_boundary_atom.simps
          comma_offset_orbit_def comma_digit_orbit_sum_def power2_eq_square}
      fun closed label theorem =
        if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
          null (Thm.tpairs_of theorem) then () else error (label ^ " is conditional")
      fun natural label term = (case HOLogic.dest_number term of (typ,n) =>
        if typ = @{typ nat} andalso n >= 0 then n else error (label ^ " is not natural"))
      fun prepare first receiver =
        let
          val _ = ignore (HOLogic.dest_list first)
          val _ = if length (HOLogic.dest_list receiver) = 46 then ()
            else error "boundary receiver table must contain 46 classes"
          val map_request = atom_map $ first
          val mapped = Simplifier.rewrite map_context (Thm.cterm_of ctxt map_request)
          val _ = if Thm.term_of (Thm.lhs_of mapped) aconv map_request then ()
            else error "boundary atom mapping changed its request"
          val literal = Thm.term_of (Thm.rhs_of mapped)
          val cells = HOLogic.dest_list literal
          fun check_live cell =
            let val (_,out) = HOLogic.dest_prod cell
            in case strip_comb out of
              (Const (name,_),[child]) =>
                if name = @{const_name Comma_Guarded_Live} andalso
                  not (is_some (try HOLogic.dest_number child))
                then error ("boundary crossing class did not reduce: " ^ Syntax.string_of_term ctxt child)
                else ()
            | _ => () end
          val _ = List.app check_live cells
          val joined = #compact_join engine 1 literal receiver
          val _ = closed "boundary compact join" joined
        in {mapped=mapped,joined=joined,literal=literal} end
      fun issue root level raw seed levels =
        let
          val _ = if root >= 0 andalso root < 16 then () else error "invalid boundary root"
          val _ = if level >= 0 andalso level <= 5 then () else error "invalid boundary receiver level"
          val digit = root mod 8 + 2
          val kind = if root < 8 then @{term Comma_N} else @{term Comma_Z}
          val n = HOLogic.mk_number @{typ nat}
          val program_binding = Drule.infer_instantiate ctxt
            [(("phase",0),Thm.cterm_of ctxt (n 0))] (nth @{thms comma_boundary_source_programs} root)
          val (source,bound) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of program_binding))
          val q = HOLogic.mk_prod (kind,HOLogic.mk_prod (n digit,n 0))
          val expected_source = @{term comma_semantic_port_program_of_source} $ (@{term comma_finite_initial} $ q)
          val _ = if source aconv expected_source then () else error "boundary root constructor mismatch"
          val program = (case bound of Const (name,_) $ p =>
            if name = @{const_name Some} then p else error "boundary root has no program"
            | _ => error "boundary root program is not literal")
          val (raw_source,first) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of raw))
          val expected_raw = @{term comma_guarded_round_rows} $ program $ n 0 $ @{term "mask 924 :: nat"}
          val _ = if raw_source aconv expected_raw then () else error "boundary raw receipt has wrong root"
          val _ = closed "boundary raw receipt" raw
          val (level_source,receiver) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of levels))
          val _ = closed "boundary receiver level" levels
          val (head,args) = strip_comb level_source
          val seeds = (case args of [k,rows] => if head = @{term comma_sparse_levels} andalso
              natural "receiver level" k = IntInf.fromInt level then rows
              else error "boundary receiver level has wrong depth"
            | _ => error "foreign receiver level proposition")
          val expected_seed = @{term "list_all2 comma_guarded_phase_equiv"} $ seeds $
            @{term "comma_guarded_source_levels 0"}
          val _ = if HOLogic.dest_Trueprop (Thm.prop_of seed) aconv expected_seed then ()
            else error "boundary receiver seed does not match level"
          val _ = closed "boundary receiver seed" seed
          val {mapped,joined,...} = prepare first receiver
          fun prove_digit proposition = Goal.prove ctxt [] [] proposition
            (fn {context,...} => simp_tac (Comma_Entry_Arithmetic.natural_context context) 1)
          val lower = prove_digit (HOLogic.mk_Trueprop (@{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ n 2 $ n digit))
          val upper = prove_digit (HOLogic.mk_Trueprop (@{term "(\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ n digit $ n 9))
          val abstract = @{thm comma_boundary_sparse_stop_exact} OF
            [lower,upper,program_binding,raw,seed,levels]
          val result = Conv.fconv_rule (Simplifier.rewrite
            (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps [mapped,joined])) abstract
          val (result_head,result_args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of result))
          val output = Thm.term_of (Thm.rhs_of joined)
          val action = Abs ("p",@{typ nat},@{term comma_symbolic_boundary_action} $ n level $
            HOLogic.mk_prod (kind,HOLogic.mk_prod (n digit,Bound 0)))
          val _ = if result_head = @{term comma_guarded_rows_exact} andalso
            (case result_args of [rows,act] => rows aconv output andalso act aconv action | _ => false)
            then () else error "boundary exact result changed root or literal row"
          val _ = closed "boundary receiver result" result
          val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Boundary receiver issuer"
            (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) [result]
          val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
            then () else error "boundary receiver uses oracle or skipped proof"
        in result end
    in {prepare=prepare,issue=issue} end
end
