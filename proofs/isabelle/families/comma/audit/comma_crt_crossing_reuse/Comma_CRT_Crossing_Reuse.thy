theory Comma_CRT_Crossing_Reuse
  imports Comma_CRT_Rep35_Publisher.Comma_CRT_Rep35_Publisher
begin

text \<open>Two guards of the same physical Entry chart select different
successors. The receiving comparison may reuse checked ordered reader pairs
while each crossing retains its own source evidence.\<close>

local_setup \<open>fn lthy =>
  let
    open Comma_CRT_Proposals
    val ctxt = Local_Theory.target_of lthy
    val thy = Proof_Context.theory_of ctxt
    val {control,summary,roots,...} = (case Comma_CRT_Arena_Registry.get thy of
      SOME arena => arena | NONE => error "Missing checked representative arena")
    fun root offset =
      (case find_first (fn (row: Comma_CRT_Guard_Batch.root) => #offset row = offset) roots of
        SOME row => row | NONE => error "Missing crossing representative")
    val current = root 0
    val prepared = Comma_CRT_Entry_Guard.prepare ctxt
    val source = Comma_CRT_Source_Partition.make ctxt prepared control
    fun selected masks offset =
      let
        val exact = materialize ctxt 1 [Items [String "cross",Number offset]]
        val read: Comma_CRT_Summary_Compare.reader = {arena=control,id= #control current,receiving=false}
        val demand: Comma_CRT_Summary_Compare.reader = {arena=exact,id=0,receiving=false}
      in #proof (Comma_CRT_Summary_Compare.compare_counted (K ()) ctxt masks I read demand) end
    val first_guard = [1,1,1,1]
    val second_guard = [4,1,4,256]
    val first_label = selected first_guard 49
    val second_label = selected second_guard 40
    val first_source = source 5000 (#control current) first_guard 0
    val second_source = source 5000 (#control current) second_guard 0
    val _ = (case Exn.capture (selected first_guard) 40 of
        Exn.Exn (ERROR _) => ()
      | _ => error "The first source guard accepted another receiving label")
    fun demand scope masks offset =
      let
        val charged = Unsynchronized.ref 0
        fun charge () = charged := !charged + 1
        val result: {proof: thm, issued: int, reused: int} =
          scope charge (#summary current) (#summary (root offset)) masks
        val _ = if !charged = #issued result then ()
          else error "Crossing proof issuance did not charge its caller"
      in result end
    fun fresh masks offset = demand (#under (Comma_CRT_Summary_Compare.summary_scope ctxt summary)) masks offset
    val independent_first = fresh first_guard 49
    val independent_second = fresh second_guard 40
    val shared = #under (Comma_CRT_Summary_Compare.summary_scope ctxt summary)
    val first = demand shared first_guard 49
    val second = demand shared second_guard 40
    val _ = if Thm.prop_of (#proof first) aconv Thm.prop_of (#proof independent_first)
        andalso Thm.prop_of (#proof second) aconv Thm.prop_of (#proof independent_second)
        andalso #issued first = #issued independent_first
        andalso #issued second < #issued independent_second
      then () else error "Shared crossing comparison changed a receipt or repeated proof issuance"
    val _ = writeln ("Crossing source issued=" ^
      commas (map Int.toString [#issued first_source,#issued second_source]) ^
      " independent comparison issued=" ^
      commas (map Int.toString [#issued independent_first,#issued independent_second]) ^
      " shared comparison issued=" ^ commas (map Int.toString [#issued first,#issued second]))
    val checked = [#proof first_source,#proof second_source,first_label,second_label,
      #proof independent_first,#proof independent_second,#proof first,#proof second]
  in #2 (Local_Theory.note ((Binding.name "comma_crt_crossing_reuse_checked",[]),checked) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_crossing_reuse_checked};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "source-authenticated crossing comparison reuse"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>

end
