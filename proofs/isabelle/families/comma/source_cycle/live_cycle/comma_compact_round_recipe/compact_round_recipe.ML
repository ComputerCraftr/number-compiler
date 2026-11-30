(* Render only kernel-checked literal request, descriptor and program facts.
   Omitted Next targets are checked against the next literal source. *)
structure Comma_Compact_Round_Recipe :
sig
  type checked_row
  val row_key: checked_row -> int * term
  val row_encoded: checked_row -> string
  val render_rows: checked_row list -> string
  val prepare: Proof.context -> term -> thm -> thm list -> thm list ->
    {payload: string, sha256: string, rows: checked_row list}
end =
struct
  datatype checked_row = Checked_Row of {phase: int, source: term, encoded: string}
  fun row_key (Checked_Row {phase,source,...}) = (phase,source)
  fun row_encoded (Checked_Row {encoded,...}) = encoded
  fun render_rows rows =
    "{\"schema\":\"comma-round-recipes-compact-v1\",\"rounds\":[" ^
      space_implode "," (map row_encoded rows) ^ "]}\n"

  fun prepare ctxt expected requests descriptors programs =
    let
      fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
        null (Thm.tpairs_of th)
      val facts = requests :: (descriptors @ programs)
      val _ = if forall closed facts then () else error "Compact recipe has conditional facts"
      val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
        then () else error "Compact recipe contains an oracle or skipped proof"
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt "Compact round recipe"
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) facts
      val (request,items) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of requests))
      val _ = if request aconv expected then () else error "Compact recipe request changed"
      val rows = HOLogic.dest_list items
      val _ = if not (null rows) andalso length rows = length descriptors then ()
        else error "Compact recipe descriptor count changed"
      fun num t = (case try HOLogic.dest_number t of
        SOME (typ,n) => if typ = @{typ nat} andalso n >= 0 then Int.toString n else error "Not a natural"
        | NONE => error "Nonliteral compact recipe field")
      fun array values = "[" ^ space_implode "," values ^ "]"
      fun nums term = array (map num (HOLogic.dest_list term))
      fun chart source =
        (case strip_comb source of
          (Const (name,_),[f,d,x]) =>
            if name = @{const_name Comma_Entry} then (true,f,d,x)
            else if name = @{const_name Comma_Near} then (false,f,d,x)
            else error "Foreign compact recipe source"
        | _ => error "Nonliteral compact recipe source")
      fun number_of_sector term =
        (case strip_comb term of
          (Const (name,_),[_]) => if name = @{const_name Comma_Descriptor_Stop} then 1 else error "Bad Stop"
        | (Const (name,_),[_,_]) => if name = @{const_name Comma_Descriptor_Cross} then 1 else error "Bad Cross"
        | (Const (name,_),[_,_,tail]) => if name = @{const_name Comma_Descriptor_Next} then
            1 + number_of_sector tail else error "Bad Next"
        | _ => error "Nonliteral descriptor")
      fun nodes term =
        (case strip_comb term of
          (Const (name,_),[source]) => if name = @{const_name Comma_Descriptor_Stop} then ([source],"null") else error "Bad Stop"
        | (Const (name,_),[source,successor]) =>
            if name = @{const_name Comma_Descriptor_Cross} then
              (case chart successor of (true,f,d,x) =>
                if num f = "1" andalso num d = "1" then ([source],num x) else error "Bad crossing target"
                | _ => error "Bad crossing chart")
            else error "Bad Cross"
        | (Const (name,_),[source,successor,tail]) =>
            if name = @{const_name Comma_Descriptor_Next} then
              let val (sources,cross) = nodes tail
                  val _ = if not (null sources) andalso successor aconv hd sources then ()
                    else error "Omitted Next target differs from next source"
              in (source::sources,cross) end else error "Bad Next"
        | _ => error "Nonliteral descriptor")
      fun program phase source th =
        let
          val (entry,f,d,x) = chart source
          val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of th))
        in
          (case (entry,args) of
            (true,[r,f',d',x',h,period,L,germ,cycle,near]) =>
              if head aconv @{term comma_entry_program_checked} andalso r aconv phase andalso
                f aconv f' andalso d aconv d' andalso x aconv x' then
                array ["0",num f,num d,num x,num h,num period,num L,num germ,nums cycle,nums near]
              else error "Entry compact program key differs"
          | (false,[f',x',germ,near]) =>
              if head aconv @{term comma_near_program_checked} andalso f aconv f' andalso x aconv x' then
                array ["1",num f,num d,num x,num germ,nums near]
              else error "Near compact program key differs"
          | _ => error "Compact sector program shape differs")
        end
      fun one (row,descriptor) (remaining,rendered) =
        let
          val (phase,source) = HOLogic.dest_prod row
          val (phase_type,phase_value) = HOLogic.dest_number phase
          val _ = if phase_type = @{typ nat} andalso 0 <= phase_value andalso phase_value < 924
            then () else error "Compact recipe phase out of range"
          val (left,right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of descriptor))
          val _ = if left aconv (@{term comma_source_round_descriptor} $ phase $ source)
            then () else error "Compact descriptor request differs"
          val (sources,cross) = nodes right
          val _ = if not (null sources) andalso hd sources aconv source then () else error "Round source differs"
          val count = number_of_sector right
          val (selected,rest) = chop count remaining
          val _ = if length selected = count then () else error "Missing compact sector programs"
          val encoded = map (fn (s,th) => program phase s th) (sources ~~ selected)
          val row_result = Checked_Row {phase=phase_value, source=source,
            encoded=array [num phase,array encoded,cross]}
        in (rest,row_result::rendered) end
      val (remaining,reversed) = fold one (rows ~~ descriptors) (programs,[])
      val _ = if null remaining then () else error "Unexpected compact sector programs"
      val checked_rows = rev reversed
      val payload = render_rows checked_rows
    in {payload=payload,sha256=Message_Digest.rep (SHA256.digest payload),rows=checked_rows} end
end
