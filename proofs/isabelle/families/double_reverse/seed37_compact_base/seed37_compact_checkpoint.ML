(* One physical transition per checked conversion. Checkpoints publish only
   the preceding kernel theorem, never a supplied or reconstructed row. *)
structure Seed37_Compact_Checkpoint =
struct
  fun checked_digit t =
    let val (ty, n) = HOLogic.dest_number t
    in ty = @{typ nat} andalso 0 <= n andalso n < 10 end
  fun checked_window t =
    let val ds = HOLogic.dest_list t
    in length ds = 5 andalso forall checked_digit ds end
  fun checked_bucket t =
    let val words = HOLogic.dest_list t
    in not (null words) andalso length words <= 64 andalso forall checked_window words end
  fun check_state state =
    let
      val (prefix, buckets) = HOLogic.dest_prod state
      val ds = HOLogic.dest_list prefix
      val rows = HOLogic.dest_list buckets
    in
      if length ds = 187 andalso forall checked_digit ds andalso
          length rows = 17 andalso forall checked_bucket rows
      then () else error "Seed37 compact state exceeds its checked aperture"
    end

  fun state_from fact =
    (case Thm.term_of (Thm.rhs_of (fact RS @{thm eq_reflection})) of
      Const (@{const_name Some}, _) $ value => value
    | _ => error "Seed37 compact checkpoint did not produce a state")

  fun issue previous stop name lthy =
  let
    val ctxt = Local_Theory.target_of lthy
    val run = @{term "rail_compact_run 187 17 seed37_rail_right seed37_rail_grow"}
    val initial = @{term rail_188_compact_initial}
    val plus = @{term "(+) :: nat \<Rightarrow> nat \<Rightarrow> nat"}
    val zero = HOLogic.mk_number @{typ nat} 0
    val block = HOLogic.mk_number @{typ nat} 1
    val digit_conv = Code_Simp.static_conv
      {ctxt = ctxt, simpset = NONE, consts = [@{const_name aperture_carry},
        @{const_name rail_188_compact_initial}]} ctxt
    val memo = Conv.cache_conv digit_conv
    fun literal t =
      (case try HOLogic.dest_number t of
        SOME (_, n) => 0 <= n andalso n < 10
      | NONE => false)
    fun reduce _ ct =
      (case Thm.term_of ct of
         Const (@{const_name aperture_carry}, _) $ d $ e =>
           if literal d andalso literal e then SOME (memo ct) else NONE
       | _ => NONE)
    val pattern = Term.map_aterms
      (fn Free (name, T) => Var ((name, 0), T) | t => t)
      @{term "aperture_carry d e"}
    val digits = Simplifier.make_simproc ctxt
      {name = "rail_decimal_pair", kind = Simplifier.Congproc false, lhss = [pattern],
       proc = fn _ => reduce, identifier = []}
    val digit_rules = put_simpset HOL_basic_ss ctxt
      |> Simplifier.add_cong @{thm conj_left_cong}
      |> Simplifier.add_cong @{thm disj_left_cong}
      |> Simplifier.add_proc digits
      |> simpset_of
    val bucket_conv = Code_Simp.static_conv
      {ctxt = ctxt, simpset = SOME digit_rules,
       consts = [@{const_name rail_grouped_right_bucket}]} ctxt
    val bucket_cache = Unsynchronized.ref (Termtab.empty: thm Termtab.table)
    val bucket_hits = Unsynchronized.ref 0
    val bucket_misses = Unsynchronized.ref 0
    val bucket_uncached = Unsynchronized.ref 0
    val bucket_stored = Unsynchronized.ref 0
    fun literal_window t =
      (case try HOLogic.dest_list t of
        SOME digits => length digits = 5 andalso forall literal digits
      | NONE => false)
    fun literal_bucket t =
      (case try HOLogic.dest_list t of
        SOME words => length words <= 64 andalso forall literal_window words
      | NONE => false)
    fun bucket_reduce _ ct =
      (case Thm.term_of ct of
        term as Const (@{const_name rail_grouped_right_bucket}, _) $ left $ right =>
          if literal_bucket left andalso literal_bucket right then
            (case Termtab.lookup (!bucket_cache) term of
              SOME fact => (bucket_hits := !bucket_hits+1; SOME fact)
            | NONE =>
                let
                  val _ = bucket_misses := !bucket_misses+1
                  val fact = bucket_conv ct
                  val _ = if !bucket_stored < 512 then
                      (bucket_cache := Termtab.update_new (term,fact) (!bucket_cache);
                       bucket_stored := !bucket_stored+1)
                    else bucket_uncached := !bucket_uncached+1
                in SOME fact end)
          else NONE
      | _ => NONE)
    val bucket_pattern = Term.map_aterms
      (fn Free (name, T) => Var ((name, 0), T) | t => t)
      @{term "rail_grouped_right_bucket left right"}
    val buckets = Simplifier.make_simproc ctxt
      {name = "rail_grouped_right_bucket", kind = Simplifier.Congproc false,
       lhss = [bucket_pattern], proc = fn _ => bucket_reduce, identifier = []}
    val rules = put_simpset HOL_basic_ss ctxt
      |> Simplifier.add_cong @{thm conj_left_cong}
      |> Simplifier.add_cong @{thm disj_left_cong}
      |> Simplifier.add_proc digits
      |> Simplifier.add_proc buckets
      |> simpset_of
    val convert = Code_Simp.static_conv
      {ctxt = ctxt, simpset = SOME rules,
       consts = [@{const_name rail_compact_run}, @{const_name seed37_rail_right},
         @{const_name seed37_rail_grow}, @{const_name rail_188_compact_initial}]} ctxt
    fun numeral n = HOLogic.mk_number @{typ nat} n
    fun compute index term =
      let
        val started = Time.now ()
        val _ = writeln ("Seed37 compact step " ^ Int.toString index ^ " started")
        val limit = if index = 0 then Time.fromSeconds 15 else Time.fromSeconds 2
        val conversion = Timeout.apply_physical limit convert (Thm.cterm_of ctxt term)
        val _ = writeln ("Seed37 compact step " ^ Int.toString index ^ " finished in " ^
          Time.toString (Time.- (Time.now (), started)) ^ "s")
        val state = (case Thm.term_of (Thm.rhs_of conversion) of
            Const (@{const_name Some}, _) $ value => value
          | _ => error "Seed37 compact step refused or did not reduce")
        val _ = check_state state
        val fact = @{thm meta_eq_to_obj_eq} OF [conversion]
      in (state, fact) end
    val (start,state,first) = (case previous of
        NONE => let val (value,fact) = compute 0 (run $ zero $ block $ initial)
          in (1,value,fact) end
      | SOME (prior_name,prior_count) =>
          let
            val fact = Proof_Context.get_thm ctxt prior_name
            val (lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of fact))
            val expected = run $ zero $ numeral prior_count $ initial
            val _ = if lhs aconv expected then ()
              else error "Seed37 prior checkpoint has a different source or clock"
            val value = state_from fact
            val _ = check_state value
          in (prior_count,value,fact) end)
    val _ = if start <= stop andalso stop <= 1152 then ()
      else error "Invalid Seed37 checkpoint interval"
    fun extend index (state,fact) =
      let
        val step_started = Time.now ()
        val (next_state,next) = compute index
          (run $ (plus $ zero $ numeral index) $ block $ state)
        val joined = @{thm rail_188_compact_run_join} OF [fact,next]
        val length_conversion = Timeout.apply_physical (Time.fromSeconds 2)
          (Code_Simp.dynamic_conv ctxt) (Thm.cterm_of ctxt (plus $ numeral index $ block))
        val _ = if Thm.term_of (Thm.rhs_of length_conversion) aconv numeral (index+1)
          then () else error "Seed37 compact step clock mismatch"
        val length_fact = @{thm meta_eq_to_obj_eq} OF [length_conversion]
        val ss = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simp length_fact
        val result = Simplifier.full_simplify ss joined
        val _ = writeln ("Seed37 completed step " ^ Int.toString index ^ " in " ^
          Time.toString (Time.- (Time.now (), step_started)) ^ "s including proof join")
      in (next_state,result) end
    val (_,result) = fold extend (start upto (stop-1)) (state,first)
    val _ = writeln ("Seed37 grouped bucket cache: hits=" ^ Int.toString (!bucket_hits) ^
      " misses=" ^ Int.toString (!bucket_misses) ^
      " distinct_cached=" ^ Int.toString (!bucket_stored) ^
      " uncached_after_cap=" ^ Int.toString (!bucket_uncached))
    val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
      then () else error "Untrusted Seed37 compact checkpoint"
  in snd (Local_Theory.note ((Binding.name name, []), [result]) lthy) end
end
