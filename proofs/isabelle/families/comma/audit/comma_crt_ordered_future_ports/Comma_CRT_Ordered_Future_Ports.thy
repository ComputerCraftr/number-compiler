theory Comma_CRT_Ordered_Future_Ports
  imports Comma_CRT_Guarded_Verifier.Comma_CRT_Guarded_Verifier
    Comma_CRT_Selector_Coverage.Comma_CRT_Selector_Coverage
begin

text \<open>One output-bearing guard transports both ordered receiving readers.
The translated box is checked one coordinate at a time, on the same source
guard and with the same signed exponent advance.\<close>

lemma comma_crt_ordered_port_box:
  assumes source: "clock \<in> comma_crt_box input"
    and width: "length receiving = 4"
    and ports: "\<forall>axis<4. input ! axis \<subseteq> comma_crt_shifted_masks delta receiving ! axis"
  shows "comma_crt_shifted_clock delta clock \<in> comma_crt_box receiving"
proof -
  have "clock \<in> comma_crt_box (comma_crt_shifted_masks delta receiving)"
    using source ports by (auto simp: comma_crt_shifted_masks_def comma_crt_box_def)
  then show ?thesis
    using comma_crt_shift_box_axes[OF width, where shift=delta] by auto
qed

ML_file "crt_ordered_future_ports.ML"

ML \<open>
  local
    open Comma_CRT_Proposals
    fun leaf k = Items [String "residue",Number k]
    fun branch axis left right =
      Items [String "branch",Number axis,
        Items [Items (map Number left),Items (map Number right)]]
    val graph = materialize @{context} 5
      [leaf 17,leaf 21,leaf 7,branch 0 [4,0] [11,2],branch 2 [32,1] [95,2]]
    val issued = Unsynchronized.ref 0
    fun reserve () =
      if !issued < 128 then issued := !issued + 1 else error "Ordered port proof exceeds its bound"
    val issue = Comma_CRT_Ordered_Future_Ports.make @{context} graph reserve
    val source = [1,2,4,8]
    val crossed = issue source 10 (3,17) (4,21)
    val initial_work = !issued
    val _ = issue source 10 (3,17) (4,21)
    val _ = if !issued = initial_work then () else error "Ordered port reread opened a checked comparison"
    val backwards = issue source (~2) (3,17) (4,7)
    val aliased = issue source 10 (3,17) (3,17)
    fun refuse description transition =
      (case Exn.capture transition () of Exn.Exn (ERROR _) => ()
        | _ => error ("Ordered port checker accepted " ^ description))
    val _ = refuse "an altered source guard" (fn () => issue [2,2,4,8] 10 (3,17) (4,21))
    val _ = refuse "an empty source guard" (fn () => issue [0,2,4,8] 10 (3,17) (4,21))
    val _ = refuse "the swapped physical slots" (fn () => issue source 10 (3,21) (4,17))
  in
    val comma_crt_ordered_future_port_controls =
      map (Thm.forall_intr
        (Thm.cterm_of @{context} Comma_CRT_Ordered_Future_Ports.clock))
        (maps (fn {north,zero} => [#1 north,#1 zero]) [crossed,backwards,aliased])
  end;
\<close>

local_setup \<open>fn lthy => #2 (Local_Theory.note
  ((Binding.name "comma_crt_ordered_port_controls_checked",[]),
    comma_crt_ordered_future_port_controls) lthy)\<close>

ML \<open>
  val facts = @{thms comma_crt_ordered_port_box comma_crt_ordered_port_controls_checked};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "ordered future receiving guards" facts;
  val _ = if null (Thm_Deps.all_oracles facts) andalso not (Thm_Deps.has_skip_proof facts)
    then () else error "Ordered future receiving guard depends on an oracle or skipped proof";
\<close>

end
