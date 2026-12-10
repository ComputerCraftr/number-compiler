theory Comma_CRT_All_Representatives
  imports Comma_CRT_Grouped_Batch_2.Comma_CRT_Grouped_Batch_2_End
begin

local_setup \<open>fn lthy =>
  let
    val ctxt = Local_Theory.target_of lthy
    val arena = (case Comma_CRT_Arena_Registry.get (Proof_Context.theory_of ctxt) of
      SOME value => value | NONE => error "Missing registered CRT arena")
    val {control,summary,roots,...} = arena
    val checker = Comma_CRT_Receipt_Interface.prepare ctxt control summary roots
    val slices = [(0,@{thm comma_crt_full_rep0_slice}),
      (10,@{thm comma_crt_full_rep10_slice}),
      (20,@{thm comma_crt_full_rep20_slice}),
      (30,@{thm comma_crt_full_rep30_slice}),
      (40,@{thm comma_crt_full_rep40_slice}),
      (50,@{thm comma_crt_full_rep50_slice}),
      (60,@{thm comma_crt_full_rep60_slice}),
      (70,@{thm comma_crt_full_rep70_slice}),
      (80,@{thm comma_crt_grouped_rep80_slice}),
      (90,@{thm comma_crt_grouped_rep90_slice}),
      (9,@{thm comma_crt_grouped_rep9_slice}),
      (19,@{thm comma_crt_grouped_rep19_slice}),
      (29,@{thm comma_crt_grouped_rep29_slice}),
      (39,@{thm comma_crt_grouped_rep39_slice}),
      (49,@{thm comma_crt_grouped_rep49_slice}),
      (59,@{thm comma_crt_grouped_rep59_slice}),
      (69,@{thm comma_crt_grouped_rep69_slice}),
      (79,@{thm comma_crt_grouped_rep79_slice}),
      (8,@{thm comma_crt_grouped_rep8_slice}),
      (18,@{thm comma_crt_grouped_rep18_slice}),
      (28,@{thm comma_crt_grouped_rep28_slice}),
      (38,@{thm comma_crt_grouped_rep38_slice}),
      (48,@{thm comma_crt_grouped_rep48_slice}),
      (58,@{thm comma_crt_grouped_rep58_slice}),
      (68,@{thm comma_crt_grouped_rep68_slice}),
      (7,@{thm comma_crt_grouped_rep7_slice}),
      (17,@{thm comma_crt_grouped_rep17_slice}),
      (27,@{thm comma_crt_grouped_rep27_slice}),
      (37,@{thm comma_crt_grouped_rep37_slice}),
      (47,@{thm comma_crt_grouped_rep47_slice}),
      (57,@{thm comma_crt_grouped_rep57_slice}),
      (6,@{thm comma_crt_full_rep6_slice}),
      (16,@{thm comma_crt_grouped_rep16_slice}),
      (26,@{thm comma_crt_grouped_rep26_slice}),
      (36,@{thm comma_crt_grouped_rep36_slice}),
      (46,@{thm comma_crt_grouped_rep46_slice}),
      (5,@{thm comma_crt_grouped_rep5_slice}),
      (15,@{thm comma_crt_grouped_rep15_slice}),
      (25,@{thm comma_crt_grouped_rep25_slice}),
      (35,@{thm comma_crt_rep35_slice}),
      (4,@{thm comma_crt_grouped_rep4_slice}),
      (14,@{thm comma_crt_grouped_rep14_slice}),
      (24,@{thm comma_crt_grouped_rep24_slice}),
      (3,@{thm comma_crt_grouped_rep3_slice}),
      (13,@{thm comma_crt_grouped_rep13_slice}),
      (2,@{thm comma_crt_grouped_rep2_slice})]
    fun refuse label action =
      (case Exn.capture action () of Exn.Exn (ERROR _) => ()
        | _ => error ("CRT full receipt accepted " ^ label))
    val _ = refuse "a missing root" (fn () => #finish checker (tl slices))
    val _ = refuse "a duplicate root" (fn () => #finish checker (hd slices :: slices))
    val _ = refuse "a wrong-root theorem" (fn () => #restore checker (#1 (hd slices)) (#2 (hd (tl slices))))
    val result = #finish_full checker slices
    val _ = if null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
      then () else error "Full CRT theorem depends on an oracle or skip"
  in #2 (Local_Theory.note ((Binding.name "comma_crt_all_representatives",[]),[result]) lthy) end
\<close>

ML \<open>
  val checked = @{thms comma_crt_all_representatives};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context}
    "all source-issued CRT representatives"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Full CRT summary depends on an oracle or skipped proof";
\<close>

end
