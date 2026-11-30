(* Every proposed program is an exact closed proposition; no computation of
   values supplied by the caller is accepted without a kernel proof. *)
structure Comma_Finite_Sector_Issuer =
struct
  fun issue ctxt request evidence =
    let
      val (head,args) = strip_comb request
      val _ = if (head aconv @{term comma_entry_program_checked} andalso length args = 10) orelse
        (head aconv @{term comma_near_program_checked} andalso length args = 4) then ()
        else error "Unsupported finite sector program request"
      val _ = if null (Term.add_frees request []) andalso null (Term.add_vars request []) then ()
        else error "Finite sector program request is not closed"
      val _ = if forall (fn fact => null (Thm.hyps_of fact) andalso Thm.nprems_of fact = 0 andalso
        null (Thm.tpairs_of fact)) evidence then () else error "Conditional finite sector program evidence"
      val expected = HOLogic.mk_Trueprop request
      val context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps evidence
      val fact = Goal.prove ctxt [] [] expected (fn _ => simp_tac context 1)
      val _ = if Thm.prop_of fact aconv expected andalso null (Thm.hyps_of fact) andalso
        Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then ()
        else error "Finite sector issuer changed the exact program proposition"
      val _ = if null (Thm_Deps.all_oracles [fact]) andalso not (Thm_Deps.has_skip_proof [fact])
        then () else error "Finite sector issuer received an oracle or skipped proof"
    in fact end
  fun render_entry ctxt theorem =
    let
      val _ = if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
        null (Thm.tpairs_of theorem) andalso null (Thm_Deps.all_oracles [theorem]) andalso
        not (Thm_Deps.has_skip_proof [theorem]) then () else error "Nonclosed finite program theorem"
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of theorem))
      val _ = if head aconv @{term comma_entry_program_checked} then () else error "Not an Entry program theorem"
      fun number t = (case try HOLogic.dest_number t of
        SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then Int.toString n else error "Non-natural program value"
        | NONE => error "Nonliteral finite program value")
      fun array value = "[" ^ space_implode "," (map number (HOLogic.dest_list value)) ^ "]"
      fun field key value = "\"" ^ key ^ "\":" ^ value
      val body = (case args of [phase,f,delta,offset,h,period,length,germ,entry,near] =>
        space_implode "," [field "kind" "\"Entry\"",field "phase" (number phase),field "leading" (number f),
          field "delta" (number delta),field "offset" (number offset),field "headroom" (number h),
          field "period" (number period),field "cycle_length" (number length),field "germ_duration" (number germ),
          field "entry_displacement" (array entry),field "germ_displacement" (array near)]
        | _ => error "Malformed checked Entry program")
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Finite program byte emission"
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) [theorem]
    in "{" ^ body ^ "}" end
  fun render_near ctxt {phase,delta} theorem =
    let
      val _ = if 0 <= phase andalso phase < 924 andalso 0 <= delta then ()
        else error "Invalid Near program key"
      val _ = if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
        null (Thm.tpairs_of theorem) andalso null (Thm_Deps.all_oracles [theorem]) andalso
        not (Thm_Deps.has_skip_proof [theorem]) then () else error "Nonclosed finite program theorem"
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of theorem))
      val _ = if head aconv @{term comma_near_program_checked} then () else error "Not a Near program theorem"
      fun number t = (case try HOLogic.dest_number t of
        SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then Int.toString n else error "Non-natural program value"
        | NONE => error "Nonliteral finite program value")
      fun array value = "[" ^ space_implode "," (map number (HOLogic.dest_list value)) ^ "]"
      fun field key value = "\"" ^ key ^ "\":" ^ value
      val body = (case args of [f,h,germ,near] =>
        space_implode "," [field "kind" "\"Near\"",field "phase" (Int.toString phase),
          field "leading" (number f),field "delta" (Int.toString delta),field "headroom" (number h),
          field "germ_duration" (number germ),field "germ_displacement" (array near)]
        | _ => error "Malformed checked Near program")
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Finite program byte emission"
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) [theorem]
    in "{" ^ body ^ "}" end
  fun publish request evidence name lthy =
    let
      val fact = issue (Local_Theory.target_of lthy) request evidence
      val (_,next) = Local_Theory.note ((Binding.name name,[]),[fact]) lthy
    in next end
end
