theory Comma_CRT_Z8_Guarded_Join
  imports Comma_CRT_Z8_Guarded_Lane3.Comma_CRT_Z8_Guarded_Lane3
begin

text \<open>Join only the four checked same-clock physical receipts. The
complete output dispatcher and whole-head publication remain separate.\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Proposals
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val registry = Comma_CRT_Class_Readers.require thy
    val current = Comma_CRT_Class_Readers.select registry Comma_CRT_Source_Partition.Zero 8
    val rows = #rows (Comma_CRT_Indexed_Future_Payloads.require thy)
    val selector = Thm.term_of (#read (get (#graph registry) (#root current)))
    val receiving = #read registry
    val phase = Free ("crt_phase",@{typ nat})
    fun instantiate bindings theorem = Drule.infer_instantiate ctxt
      (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) bindings) theorem
    val source = instantiate [("crt_phase",phase)] @{thm comma_crt_z8_source_outcome}
    val (physical_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of source))
    val (_,clock) = Term.dest_comb physical_lhs
    val dispatch = instantiate [("c",clock)] @{thm comma_crt_z8_lane0_dispatch}
    val physical_output = @{thm trans} OF [dispatch,source]
    val (dispatch_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of dispatch))
    val (head,_) = Term.dest_comb dispatch_lhs
    val (output,_) = Term.dest_comb head
    val (output,_) = Term.dest_comb output
    val lanes = map (instantiate [("crt_phase",phase)])
      @{thms comma_crt_z8_lane0_guarded_receipt comma_crt_z8_lane1_guarded_receipt
        comma_crt_z8_lane2_guarded_receipt comma_crt_z8_lane3_guarded_receipt}
    fun exact_lane (mask,lane) =
      let val guard = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (clock,@{term comma_crt_box} $ Comma_CRT_Guarded_Cofactor.guard [mask,7,127,2047]))
      in (case Thm.prems_of lane of [premise] => premise aconv guard | _ => false) end
    fun require_lanes expected_kind expected_selector candidates =
      let
        val _ = if forall exact_lane ([1,2,4,8] ~~ candidates) then ()
          else error "Z8 lane has a foreign physical clock or guard"
        val first = HOLogic.dest_Trueprop (Thm.concl_of (hd candidates))
        val (receipt,physical) = (case HOLogic.dest_conj first of
            [receipt,physical] => (receipt,physical)
          | _ => error "Z8 lane must contain exactly the ordered receipt and physical output")
        val _ = (case Term.strip_comb receipt of
            (Const (name,_),[found_rows,found_selector,found_receiving,found_output,kind,digit,c]) =>
              if name = @{const_name comma_crt_guarded_row_receipt} andalso
                found_rows aconv rows andalso found_selector aconv expected_selector andalso
                found_receiving aconv receiving andalso found_output aconv output andalso
                kind aconv expected_kind andalso digit aconv nat 8 andalso c aconv clock then ()
              else error "Z8 lane has a foreign ordered action"
          | _ => error "Z8 lane has a malformed receipt")
        val _ = if physical aconv HOLogic.dest_Trueprop (Thm.concl_of physical_output) andalso
            forall (fn lane => HOLogic.dest_Trueprop (Thm.concl_of lane) aconv first) candidates then ()
          else error "Z8 lanes disagree on the physical output or ordered successor"
      in first end
    fun require_refusal expected check =
      (case Exn.capture check () of
        Exn.Exn (ERROR message) =>
          if message = expected then () else error ("Unexpected Z8 lane refusal: " ^ message)
      | _ => error "Z8 join admitted a receipt from another source or lane")
    val north = Comma_CRT_Class_Readers.select registry Comma_CRT_Source_Partition.North 8
    val north_selector = Thm.term_of (#read (get (#graph registry) (#root north)))
    val _ = require_refusal "Z8 lane has a foreign ordered action"
      (fn () => require_lanes @{term Comma_N} north_selector lanes)
    val _ = require_refusal "Z8 lane has a foreign physical clock or guard"
      (fn () => require_lanes @{term Comma_Z} selector (nth lanes 1 :: hd lanes :: drop 2 lanes))
    val first = require_lanes @{term Comma_Z} selector lanes
    val property = lambda clock first
    val joined = Comma_CRT_Guarded_Cofactor.join_on ctxt ["crt_phase"] clock
      [15,7,127,2047] 0 ([1,2,4,8] ~~ lanes) property
  in #2 (Local_Theory.note ((Binding.name "comma_crt_z8_guarded_physical_join",[]),[joined]) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_z8_guarded_physical_join
    comma_crt_z8_lane0_guarded_receipt comma_crt_z8_lane1_guarded_receipt
    comma_crt_z8_lane2_guarded_receipt comma_crt_z8_lane3_guarded_receipt};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Z8 guarded physical join and ordered lane receipts" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso
      not (Thm_Deps.has_skip_proof checked) then ()
    else error "Z8 guarded join depends on an oracle or skip";
\<close>

end
