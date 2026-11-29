structure Comma_B32_Base_Row_Issuer =
struct
  fun name cid = "comma_guarded_b32_base_row_" ^ Int.toString cid
  fun row_from_source cid source =
    let
      val _ = if cid >= 0 andalso cid < 46 then () else error "invalid base-row class"
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of source))
      val expected = @{term comma_guarded_bad_rows} $ (@{term comma_guarded_decade_atom} $
        HOLogic.mk_number @{typ nat} cid)
      val row = (case args of [value,actual] =>
          if head aconv @{term comma_guarded_phase_equiv} andalso actual aconv expected then value
          else error "base-row source has wrong class or orientation"
        | _ => error "base-row source has foreign shape")
      val _ = if null (Thm.hyps_of source) andalso Thm.nprems_of source = 0 andalso
        null (Thm.tpairs_of source) then () else error "base-row source is conditional"
      val _ = ignore (HOLogic.dest_list row)
    in row end
  fun check row fact =
    let
      val expected = @{term comma_sparse_compact} $ row
      val _ = if Thm.term_of (Thm.lhs_of fact) aconv expected andalso null (Thm.hyps_of fact) andalso
        Thm.nprems_of fact = 0 andalso null (Thm.tpairs_of fact) then ()
        else error "foreign or conditional row compact receipt"
      val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of fact)))
    in fact end
  fun publish session cid source reuse lthy =
    Comma_Proof_Profile.semantic_scope session "sparse-base-shard" (SOME cid) NONE "base-row-compact" (fn _ =>
    let
      val ctxt = Local_Theory.target_of lthy
      val row = row_from_source cid source
      val fact = (case reuse of SOME existing => existing
        | NONE => #compact (Comma_Sparse_Insert_Prefix.make ctxt) row) |> check row
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt session
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) [source,fact]
      val _ = if null (Thm_Deps.all_oracles [source,fact]) andalso not (Thm_Deps.has_skip_proof [source,fact])
        then () else error "base-row issuer uses oracle or skipped proof"
      val (_,lthy') = Local_Theory.note ((Binding.name (name cid),[]),[fact]) lthy
    in lthy' end)
end
