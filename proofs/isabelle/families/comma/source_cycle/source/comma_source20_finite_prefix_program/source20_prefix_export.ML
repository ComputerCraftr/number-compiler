(* Export only the literal program table already checked by the kernel. *)
structure Comma_Source20_Prefix_Export =
struct
  fun prepare ctxt =
    let
      val table_def = @{thm comma_source20_finite_programs_def}
      val checked = @{thms comma_source20_finite_programs_checked
        comma_source20_program_chain_exact
        comma_source20_small_sector_receipts_exact comma_source_startup_unique
        comma_source20_startup_edges comma_source20_to_p5_unique}
      val generic = @{thms comma_source_fixed_sector_period_cut
        comma_source20_program_cut_exact comma_source_startup_unique_children}
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Source20 finite program bytes"
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths)
        (table_def :: (checked @ generic))
      val _ = if forall (fn th => null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
        null (Thm.tpairs_of th) andalso null (Thm_Deps.all_oracles [th]) andalso
        not (Thm_Deps.has_skip_proof [th])) (table_def :: checked) then ()
        else error "Source20 finite program authority is not closed"
      val _ = if null (Thm_Deps.all_oracles generic) andalso not (Thm_Deps.has_skip_proof generic)
        then () else error "Source20 generic cut contains an oracle or skipped proof"
      fun number term =
        (case try HOLogic.dest_number term of
          SOME (typ, n) => if typ = @{typ nat} andalso n >= 0 then Int.toString n
            else error "Source20 program has a non-natural numeral"
        | NONE => error "Source20 program has a nonliteral numeral")
      fun field key value = "\"" ^ key ^ "\":" ^ value
      fun array value = "[" ^ space_implode "," (map number (HOLogic.dest_list value)) ^ "]"
      fun row term =
        (case strip_comb term of
          (Const (name, _), [source, duration, target, leading, scale, length, period, offsets]) =>
            if name = @{const_name Comma_Source20_Sector} then
              "{" ^ space_implode "," [field "source" (number source), field "duration" (number duration),
                field "target" (number target), field "leading" (number leading), field "scale" (number scale),
                field "cycle_length" (number length), field "period" (number period),
                field "displacements" (array offsets)] ^ "}"
            else error "Source20 program has a foreign constructor"
        | _ => error "Source20 program has a malformed row")
      val rows = HOLogic.dest_list (Thm.term_of (Thm.rhs_of (mk_meta_eq table_def)))
      val _ = if length rows = 27 then () else error "Source20 program does not cover 27 sectors"
      val payload = "{\"schema\":\"comma-source20-prefix-v1\",\"startup\":[20,22,46,107],\"rows\":[" ^
        space_implode "," (map row rows) ^ "]}\n"
    in payload end

  fun publish ctxt =
    let
      val payload = prepare ctxt
      val _ = Export.export (Proof_Context.theory_of ctxt)
        (Path.explode_binding0 "comma-source20-prefix-v1.json") [XML.Text payload]
      val _ = writeln ("Source20 prefix bytes=" ^ Int.toString (size payload) ^
        " sha256=" ^ Message_Digest.rep (SHA256.digest payload))
    in () end
end
