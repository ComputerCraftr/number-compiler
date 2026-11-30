structure Comma_B32_Base_Row_Shards =
struct
  val name = Comma_B32_Base_Row_Issuer.name
  val check = Comma_B32_Base_Row_Issuer.check
  fun source_rows ctxt =
    let
      val seed = Proof_Context.get_thm ctxt "comma_guarded_b32_seed_level_zero"
      val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of seed))
      val rows = (case args of [relation,values,actual] =>
          if head aconv @{term "list_all2 :: (comma_guarded_row \<Rightarrow> comma_guarded_row \<Rightarrow> bool)
            \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list \<Rightarrow> bool"} andalso
            relation aconv @{term comma_guarded_phase_equiv} andalso actual aconv @{term "comma_guarded_bad_levels 0"}
          then values else error "foreign Bad source vector"
        | _ => error "foreign Bad source vector shape")
      val _ = if null (Thm.hyps_of seed) andalso Thm.nprems_of seed = 0 andalso null (Thm.tpairs_of seed)
        andalso length (HOLogic.dest_list rows) = 46 then () else error "conditional or incomplete Bad source vector"
    in rows end
  fun publish session cid reuse lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val facts = Proof_Context.get_thms ctxt "comma_guarded_seed_rows"
      val _ = if length facts = 46 andalso cid >= 0 andalso cid < 46 then ()
        else error "missing ordered Bad source receipts"
      val source = nth facts cid
      val row = Comma_B32_Base_Row_Issuer.row_from_source cid source
      val expected = nth (HOLogic.dest_list (source_rows ctxt)) cid
      val _ = if row aconv expected then () else error "Bad receipt differs from seed vector class"
    in Comma_B32_Base_Row_Issuer.publish session cid source reuse lthy end
  fun publish_level session lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val seeds = source_rows ctxt
      val rows = HOLogic.dest_list seeds
      val facts = map (Proof_Context.get_thm ctxt o name) (0 upto 45)
      val _ = List.app (fn (row,fact) => ignore (check row fact)) (rows ~~ facts)
      val table = fold (fn (row,fact) => Termtab.update (row,fact)) (rows ~~ facts) Termtab.empty
      fun compactor row = (case Termtab.lookup table row of SOME fact => check row fact
        | NONE => error "missing exact base-row receipt")
      val result = #base_with (Comma_Sparse_Levels.make ctxt session) compactor seeds
      val _ = Comma_Proof_Dependency_Audit.require_paths ctxt session
        (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) [result]
      val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
        then () else error "assembled base level uses oracle or skipped proof"
      val (_,lthy') = Local_Theory.note ((Binding.name "comma_guarded_b32_level_0",[]),[result]) lthy
    in lthy' end
end
