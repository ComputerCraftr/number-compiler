theory Comma_CRT_Head_N2_Lane
  imports Comma_CRT_Future_All_Heads.Comma_CRT_Future_All_Heads
begin

text \<open>Two guarded reads of the same physical N2 source. One fixes the
mod-4 and mod-3 selectors; the other admits two mod-4 selectors with the
remaining coordinates fixed. The source proof consumes each CRT rectangle
directly.\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Proposals
    val ctxt = Local_Theory.target_of lthy
    val {graph,heads} = Comma_CRT_Future_Head_Registry.require (Proof_Context.theory_of ctxt)
    val {proposal,...} = Comma_CRT_Real_Head_Inputs.require (Proof_Context.theory_of ctxt)
    val top = (case proposal of Object fields => fields | _ => error "Missing head proposal")
    val source = (case field "source_control" top of Object fields => fields
      | _ => error "Missing head source bindings")
    val bindings = (case field "bindings" source of Items rows => rows
      | _ => error "Malformed head source bindings")
    fun wanted (Items [String "near",Items [String "near",Number 1,Number 0,Number 1],_,_,_]) = true
      | wanted (Items [String "entry",Items [String "entry",Number 2,Number 0,Number 91],_,_,_,_]) = true
      | wanted _ = false
    val selected = filter wanted bindings
    val _ = if length selected = 2 then () else error "N2 local chart binding is incomplete"
    val rows = Comma_CRT_Source_Charts.load ctxt {nodes=graph,roots=[],bindings=selected}
    fun find chart = (case Termtab.lookup rows (Comma_CRT_Source_Charts.chart_term chart) of
      SOME value => value | NONE => error "N2 local chart binding is missing")
    val first = find (Comma_CRT_Source_Charts.Near (1,0,1))
    val next = find (Comma_CRT_Source_Charts.Entry (2,0,91))
    val _ = (case #action first of
        Comma_CRT_Source_Charts.Near_Action
          (Comma_CRT_Source_Charts.Next (Comma_CRT_Source_Charts.Entry (2,0,91))) => ()
      | _ => error "N2 local source has a different physical successor")
    val head = (case find_first (fn ({side,digit,...}: Comma_CRT_Boundary_Head_Adapter.head) =>
        side = Comma_CRT_Source_Partition.North andalso digit = 2) heads of
          SOME value => value | NONE => error "Missing N2 physical head")
    val first_read = Thm.term_of (#read (#observation first))
    val next_read = Thm.term_of (#read (#observation next))
    val _ = if #id (#observation first) = #control head andalso first_read aconv next_read then ()
      else error "N2 canonical source readers differ"
    val reader_eq = Goal.prove ctxt [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (first_read,next_read)))
      (fn {context,...} => SOLVED' (resolve_tac context @{thms refl}) 1)
    val started = Time.now ()
    val source_issue = #boundary (Comma_CRT_Source_Partition.prepare ctxt
      (Comma_CRT_Entry_Guard.prepare ctxt) graph)
    fun refuse label action = (case Exn.capture action () of Exn.Exn (ERROR _) => ()
      | _ => error ("N2 source lane accepted " ^ label))
    val _ = refuse "an empty guard" (fn () => source_issue 250 (#control head)
      [1,0,127,2047] Comma_CRT_Source_Partition.North 2)
    fun corrupt (Items [String "near",position,Number id,Number increment,target]) =
          Items [String "near",position,Number id,Number (increment+1),target]
      | corrupt row = row
    val _ = refuse "an altered physical Near increment" (fn () =>
      Comma_CRT_Source_Charts.load ctxt {nodes=graph,roots=[],bindings=map corrupt selected})
    fun certify masks start =
      let
        val result = source_issue 250 (#control head) masks Comma_CRT_Source_Partition.North 2
        val _ = writeln ("CRT N2 genuine lane guard=" ^ commas (map Int.toString masks) ^
          " issued=" ^ Int.toString (#issued result) ^ " splits=" ^ Int.toString (#splits result) ^
          " elapsed_ms=" ^ LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (),start))))
      in #proof result end
    val broad = certify [1,2,127,2047] started
    val class_guard = certify [10,2,2,2] (Time.now ())
    val proofs = #equations first @ [reader_eq,broad,class_guard]
    val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt "N2 canonical lane" proofs
    val _ = if null (Thm_Deps.all_oracles proofs) andalso not (Thm_Deps.has_skip_proof proofs)
      then () else error "N2 canonical lane used an oracle or skip"
    val (_,next) = Local_Theory.note ((Binding.name "comma_crt_n2_canonical_source_lane",[]),
      #equations first @ [reader_eq,broad]) lthy
  in #2 (Local_Theory.note ((Binding.name "comma_crt_n2_class_guard_source",[]),[class_guard]) next) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_n2_canonical_source_lane comma_crt_n2_class_guard_source};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context} "N2 canonical source lane" checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "N2 source lane used an oracle or skip";
\<close>
end
