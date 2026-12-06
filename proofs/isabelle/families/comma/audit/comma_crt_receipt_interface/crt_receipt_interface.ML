(* Independently built slice theorems are accepted only at the exact fixed
   graph, representative and guard scope of this invocation. *)
structure Comma_CRT_Receipt_Interface =
struct
  structure Batch = Comma_CRT_Guard_Batch
  structure Consumer = Comma_CRT_Summary_Region_Consumer
  structure Region = Comma_CRT_Guard_Union
  structure Replay = Comma_CRT_Synchronized_Replay

  fun prepare ctxt control_graph summary_graph (roots: Batch.root list) =
    let
      val by_offset = fold (fn (root: Batch.root) => fn known =>
        if Inttab.defined known (#offset root) then error "Duplicate CRT receipt root"
        else Inttab.update_new (#offset root,root) known) roots Inttab.empty
      val _ = if null roots then error "Empty CRT receipt scope" else ()
      val consumer = Consumer.prepare ctxt control_graph summary_graph roots
      val {control,summary,region,scope,...} = #readers consumer
      fun restore offset proof =
        let
          val root = (case Inttab.lookup by_offset offset of SOME root => root
            | NONE => error "CRT slice names an undeclared representative")
          val slice = Consumer.source_slice root (Region.region (#guards root))
          val goal = HOLogic.mk_Trueprop
            (@{term comma_crt_summary_slice_checked} $ slice $ region $ control $ summary)
          val normalized = Consumer.normalize_theorem proof
          val _ = if Thm.nprems_of normalized = 0 andalso null (Thm.hyps_of normalized)
              andalso Thm.prop_of normalized aconv Envir.beta_eta_contract goal
              andalso not (Thm_Deps.has_skip_proof [normalized]) then ()
            else error "CRT slice theorem does not match the declared graph and guard"
          val _ = if null (Thm_Deps.all_oracles [normalized]) then ()
            else error "CRT slice theorem depends on an oracle"
        in {offset=offset,slice=slice,checked=normalized}: Consumer.checked_root end
      fun finish numbered =
        let
          val offsets = map #1 numbered
          val _ = if sort int_ord offsets = Inttab.keys by_offset then ()
            else error "CRT slices do not cover exactly the declared representatives"
        in #finish consumer (map (fn (offset,proof) => restore offset proof) numbered) end
      fun finish_full numbered =
        let
          val guards = map (fn ({offset,guards,...}: Batch.root) => (offset,guards)) roots
          val expected = map (fn offset => (offset,[Replay.full])) Replay.representative_offsets
          val _ = if guards = expected then ()
            else error "CRT full summary requires every representative and its complete clock guard"
          val rules = put_simpset HOL_basic_ss ctxt |>
            Simplifier.add_simps @{thms list.map comma_offset_representatives_def}
          val scope_fact = Simplifier.simplify rules @{thm comma_crt_complete_receiving_scope}
          val goal = HOLogic.mk_Trueprop (HOLogic.mk_eq (scope,@{term comma_crt_full_receiving_scope}))
          val coverage = Goal.prove ctxt [] [] goal (fn {context,...} =>
            resolve_tac context [scope_fact] 1)
          val summary_checked = @{thm comma_crt_complete_region_summary} OF
            [coverage,finish numbered]
          val _ = Comma_Proof_Dependency_Audit.require_native_clean ctxt
            "Complete source-issued CRT summary" [summary_checked]
        in summary_checked end
    in {group= #group consumer,restore=restore,finish=finish,finish_full=finish_full,
      readers= #readers consumer} end

  fun representatives ctxt (roots: Batch.root list) =
    let
      val offsets = map #offset roots
      val _ = if length offsets = length (distinct (op =) offsets) then ()
        else error "Duplicate CRT representative"
      val values = map Comma_CRT_Proposals.nat offsets
      val expected = HOLogic.mk_eq (HOLogic.mk_set @{typ nat} values,
        @{term "set comma_offset_representatives"})
    in Goal.prove ctxt [] [] (HOLogic.mk_Trueprop expected)
      (fn {context,...} => SOLVED' (simp_tac (context |> Simplifier.add_simps
        @{thms comma_offset_representatives_def})) 1) end
end
