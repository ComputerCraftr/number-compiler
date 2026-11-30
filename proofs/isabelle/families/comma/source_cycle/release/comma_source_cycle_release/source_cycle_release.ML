(* The wheel release is the canonical envelope of the checked graph, native
   dispatch programs, and the exact finite source20 prefix. *)
structure Comma_Source_Cycle_Release_Export =
struct
  fun exactly_closed theorem =
    Thm.prop_of theorem aconv @{prop comma_source_cycle_release_contract} andalso
    null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
    null (Thm.tpairs_of theorem) andalso not (Thm_Deps.has_skip_proof [theorem])

  fun unique_rounds rows =
    let
      fun add row (seen,acc) =
        let
          val (phase,source) = Comma_Compact_Round_Recipe.row_key row
          val key = HOLogic.mk_prod (HOLogic.mk_number @{typ nat} phase,source)
          val encoded = Comma_Compact_Round_Recipe.row_encoded row
        in
          (case Termtab.lookup seen key of
            NONE => (Termtab.update (key,encoded) seen,row::acc)
          | SOME earlier =>
              if earlier = encoded then (seen,acc)
              else error "Conflicting checked programs for the same phase and source")
        end
    in rev (#2 (fold add rows (Termtab.empty,[]))) end

  fun json_object payload =
    if size payload > 2 andalso String.sub (payload,0) = #"{" andalso
      String.isSuffix "}\n" payload
    then String.substring (payload,0,size payload - 1)
    else error "Native release component has a noncanonical envelope"

  fun publish ctxt authority graph prelude cycle =
    let
      val label = "Production source-cycle release"
      val _ = if exactly_closed authority then ()
        else error "Expected the exact closed production source-cycle theorem"
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt label
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
        [authority]
      val _ = if length prelude = 6 andalso length cycle = 1238 then ()
        else error "Native recipe inputs do not cover every checked round request"
      val unique = unique_rounds (prelude @ cycle)
      val graph = #payload (Comma_Source_Cycle_Export.prepare ctxt graph)
      val prefix = Comma_Source20_Prefix_Export.prepare ctxt
      val recipes = Comma_Compact_Round_Recipe.render_rows unique
      val bytes = "{\"schema\":\"comma-source-cycle-release-v4\",\"cycle\":" ^
        json_object graph ^ ",\"recipes\":" ^ json_object recipes ^
        ",\"prefix\":" ^ json_object prefix ^ "}\n"
      val _ = if size bytes <= 2 * 1024 * 1024 then ()
        else error "Native release exceeds the existing 2 MiB intake limit"
      val digest = Message_Digest.rep (SHA256.digest bytes)
      val _ = Export.export (Proof_Context.theory_of ctxt)
        (Path.explode_binding0 "comma/source-cycle-v4.json") [XML.Text bytes]
      val _ = writeln ("Source-cycle native payload bytes=" ^ Int.toString (size bytes) ^
        " unique round records=" ^ Int.toString (length unique) ^ " sha256=" ^ digest)
    in () end
end
