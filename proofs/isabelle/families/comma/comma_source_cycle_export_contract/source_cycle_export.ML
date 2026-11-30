(* The payload encodes only the 314 checked point-cycle rows.  It does not
   serialize the MDD, an unauthenticated full graph, or a runtime writer. *)
structure Comma_Source_Cycle_Export =
struct
  type row = {north: bool, digit: int, phase: int, crossings: int, fork: int}
  fun number label t =
    (case try HOLogic.dest_number t of
      SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then n
        else error (label ^ " must be a natural number")
    | NONE => error (label ^ " must be a literal"))
  fun kind term =
    if term aconv @{term Comma_N} then true
    else if term aconv @{term Comma_Z} then false
    else error "Source cycle has an invalid boundary kind"
  fun read_row row : row =
    let
      val (q,rest) = HOLogic.dest_prod row
      val (crossings,fork) = HOLogic.dest_prod rest
      val (tag,coords) = HOLogic.dest_prod q
      val (digit,phase) = HOLogic.dest_prod coords
      val parsed = {north=kind tag, digit=number "digit" digit,
        phase=number "phase" phase, crossings=number "crossings" crossings,
        fork=number "fork" fork}
      val _ = if #digit parsed >= 2 andalso #digit parsed <= 9 andalso #phase parsed < 924 andalso
        #fork parsed >= 2 andalso #fork parsed <= 9 then () else error "Invalid source cycle row"
    in parsed end
  fun key ({north,digit,phase,...}: row) = (north,digit,phase)
  fun tag true = "N" | tag false = "Z"
  fun field label value = "\"" ^ label ^ "\":" ^ value
  fun quote value = "\"" ^ value ^ "\""
  fun render_row (row: row) (following: row) =
    let
      val _ = if #digit following = #fork row andalso
        #phase following = (#phase row + #crossings row) mod 924 then ()
        else error "Cycle payload adjacency changed"
    in "{" ^ space_implode ","
      [field "kind" (quote (tag (#north row))), field "digit" (Int.toString (#digit row)),
       field "phase" (Int.toString (#phase row)), field "crossings" (Int.toString (#crossings row)),
       field "fork" (Int.toString (#fork row)), field "selected" (quote (tag (#north following)))] ^ "}" end
  fun require_contract ctxt theorem =
    let
      val expected = @{prop comma_source_cycle_export_contract}
      val checked = if Thm.prop_of theorem aconv expected andalso null (Thm.hyps_of theorem) andalso
        Thm.nprems_of theorem = 0 andalso null (Thm.tpairs_of theorem) then theorem
        else error "Expected an exact closed source cycle release contract"
      val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "Source cycle export" [checked]
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Source cycle export"
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) [checked]
      val _ = if null (Thm_Deps.all_oracles [checked]) andalso not (Thm_Deps.has_skip_proof [checked])
        then () else error "Source cycle contract has an oracle or skipped proof"
    in checked end
  fun prepare ctxt theorem =
    let
      val _ = require_contract ctxt theorem
      val definition = mk_meta_eq @{thm comma_source_live_cycle_candidate_def}
      val rows = Thm.term_of (Thm.rhs_of definition) |> HOLogic.dest_list |> map read_row
      val _ = if length rows = 314 then () else error "Source cycle must have 314 rows"
      val keys = map key rows
      val _ = if length (distinct (op =) keys) = length keys then ()
        else error "Source cycle has duplicate marker keys"
      val _ = if hd keys = (true,2,10) then () else error "Unexpected source cycle origin"
      val following = tl rows @ [hd rows]
      val body = space_implode "," (map (fn (row,next) => render_row row next) (rows ~~ following))
      val payload = "{\"schema\":\"comma-source-cycle-v4\",\"origin\":[\"N\",2,10],\"rows\":[" ^ body ^ "]}\n"
      val digest = Message_Digest.rep (SHA256.digest payload)
    in {payload=payload,sha256=digest} end
  fun verify ctxt theorem {payload,sha256} =
    let val canonical = prepare ctxt theorem
    in if payload = #payload canonical andalso sha256 = #sha256 canonical then ()
       else error "Source cycle payload or SHA-256 differs from certified canonical bytes" end
  (* Deliberately no publication: the installed writer must first be proven
     equivalent to the native checked source writer. *)
end
