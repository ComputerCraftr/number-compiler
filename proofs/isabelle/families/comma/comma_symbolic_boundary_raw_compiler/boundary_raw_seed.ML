structure Comma_Boundary_Raw_Seed =
struct
  fun publish session requested_roots lthy =
  let
  fun issue root current =
  Comma_Proof_Profile.semantic_scope session
    "boundary-source-row" (SOME root) NONE "guarded-row" (fn parent =>
  let
    val ctxt = Local_Theory.target_of current
    val _ = if 0 <= root andalso root < 16 then () else error "boundary root is out of range"
    val binding = nth @{thms comma_boundary_source_programs} root
    val (_,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of binding))
    val program = (case rhs of Const (name,_) $ p =>
      if name = @{const_name Some} then p else error "boundary program binding is not Some"
      | _ => error "boundary program binding is not literal")
    val _ = if root <> 0 orelse program aconv @{term "Comma_Near_Boundary_Program 1"} then ()
      else error "first boundary program is not N2"
    val zero = HOLogic.mk_number @{typ nat} 0
    val builder = Comma_Boundary_Raw_Row.make ctxt session root parent
    val full_eq = Thm.transitive (Thm.symmetric (mk_meta_eq @{thm comma_guard_full_phase}))
      (#guard (#guards builder) 1 0 0)
    val full = Thm.term_of (Thm.rhs_of full_eq)
    val round = #issue builder program zero full
    val row_function = @{term comma_guarded_round_rows} $ program $ zero
    val support_eq = Thm.combination (Thm.reflexive (Thm.cterm_of ctxt row_function)) full_eq
    val theorem = Thm.transitive support_eq (round RS @{thm eq_reflection}) RS @{thm meta_eq_to_obj_eq}
    val (left,right) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of theorem))
    val expected = row_function $ @{term "mask 924 :: nat"}
    val _ = if left aconv expected andalso null (Thm.hyps_of theorem) andalso
      Thm.nprems_of theorem = 0 andalso null (Thm.tpairs_of theorem) then ()
      else error "boundary row lost its exact source request"
    val count = length (HOLogic.dest_list right)
    val _ = Output.physical_stderr ("boundary root=" ^ Int.toString root ^ " raw_row_entries=" ^ Int.toString count ^
      " " ^ #counts builder () ^ "\n")
    val name = if root = 0 then "comma_boundary_n2_raw_rows"
      else "comma_boundary_raw_rows_" ^ Int.toString root
    val (_,lthy') = Local_Theory.note ((Binding.name name,[]),[theorem]) current
  in lthy' end)
  in fold issue requested_roots lthy end
end
