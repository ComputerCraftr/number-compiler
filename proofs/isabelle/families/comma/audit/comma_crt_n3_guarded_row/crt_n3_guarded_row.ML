(* One non-singleton source rectangle, one shared ordered class row. *)
structure Comma_CRT_N3_Guarded_Row =
struct
  open Comma_CRT_Proposals
  structure Source = Comma_CRT_Source_Partition
  structure Compare = Comma_CRT_Summary_Compare
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Real = Comma_CRT_Ordered_Real_Future
  structure Row = Comma_CRT_N3_Row_Join

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
      val fields = Real.object_fields proposal
      val heads = Real.list_field "readers" fields
      val (selectors,_) = materialize_in false ctxt 10000 (Real.list_field "nodes" fields)
      val {graph=control,heads=admitted} = Comma_CRT_Future_Head_Registry.require thy
      val source_root = (case find_first
          (fn ({side,digit,...}: Comma_CRT_Boundary_Head_Adapter.head) =>
             side = Source.North andalso digit = 3) admitted of
          SOME head => #control head | NONE => error "Missing checked N3 control")
      fun read_root side digit = #selector (Real.head side digit heads)
      val n3 = read_root "N" 3
      val n5 = read_root "N" 5
      val z5 = read_root "Z" 5
      val masks = [2,2,16,40]
      val box = @{term comma_crt_box} $ Cofactor.guard masks
      val work = Unsynchronized.ref 0
      fun reserve () = if !work < 250 then work := !work + 1
        else error "Guarded N3 row exhausted its proof budget"
      fun selected id expected =
        #proof (Real.readout reserve ctxt selectors masks id expected)
      val parent = selected n3 8
      val north = selected n5 0
      val zero = selected z5 3645
      val stop = materialize ctxt 1 [Items [String "stop",Number 5]]
      val stops = #proof (Compare.compare_counted reserve ctxt masks I
        {arena=control,id=source_root,receiving=false} {arena=stop,id=0,receiving=false})
      val raw_source =
        the_single (Comma_CRT_Physical_Head_Readout.issue ctxt [(Source.North,3)])
      val class_facts = @{thms comma_future_dead_scoped_8}
      val (label,slots) = (hd class_facts,@{thm comma_crt_n3_checked_slots} OF [nth class_facts 1])
      val rows = Row.row_term label
      val (class_reader,reader_def,updated) =
        Row.define_class_reader "comma_crt_n3_guarded_class_reader" 5
          (Row.reader parent,Row.reader north,Row.reader zero) lthy
      val context = Local_Theory.target_of updated
      val controls = @{term comma_crt_checked_head_controls}
      val p = Free ("n3_phase",@{typ nat})
      val summary = Free ("summary",@{typ "comma_summary_clock \<Rightarrow> nat \<Rightarrow>
        nat \<times> comma_decade_terminal"})
      val clock = @{term comma_summary_clock_of} $ p
      val boundary = HOLogic.mk_prod (@{term Comma_N},HOLogic.mk_prod (nat 3,p))
      val inside = HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,box))
      val valid = HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ boundary)
      val output = @{term comma_crt_source_output_reader} $ summary $ controls
      fun instantiate ctxt pairs theorem =
        Drule.infer_instantiate ctxt
          (map (fn (key,value) => ((key,0),Thm.cterm_of ctxt value)) pairs) theorem
      val property = @{term "comma_future_head_row_binding ::
        nat comma_future_labeled_class_row list \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
        (comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow>
          (nat \<times> comma_decade_terminal) option) \<Rightarrow> comma_boundary_state \<Rightarrow> bool"}
      val fact = Goal.prove context ["summary","n3_phase"] [valid,inside]
        (HOLogic.mk_Trueprop (property $ rows $ class_reader $ output $ boundary))
        (fn {context,prems} =>
          let
            val source = instantiate context [("summary",summary),("q",boundary)]
              @{thm comma_crt_source_head_projection} OF [hd prems]
            fun at_clock raw =
              instantiate context [("crt_clock",clock)] raw OF [nth prems 1]
            val chart = instantiate context [("crt_phase",p)] raw_source
            val checked_stop = @{thm comma_crt_n3_guarded_control_from_reads}
              OF [chart,at_clock stops]
            val rule = instantiate context [("rows",rows),("class_reader",class_reader),
              ("summary",summary),("controls",controls),("p",p),("cid",nat 8),
              ("n",nat 0),("z",nat 3645)] @{thm comma_crt_n3_row_from_checked_ports}
            val step = rule OF [source,checked_stop]
            fun discharge exact i = SOLVED' (simp_tac
              (put_simpset HOL_basic_ss context |> Simplifier.add_simps
                ([reader_def,at_clock exact] @
                 @{thms if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
                   num.simps simp_thms comma_boundary_kind.distinct}))) i
          in resolve_tac context [step] 1 THEN discharge parent 1 THEN discharge north 1 THEN
            discharge zero 1 THEN resolve_tac context [label] 1 THEN resolve_tac context [slots] 1 end)
      val _ = Comma_Proof_Profile.report ("N3 guarded class row comparisons=" ^ Int.toString (!work))
      val _ = Real.reject "swapped guarded N5/Z5 slots" (fn () => selected z5 0)
    in #2 (Local_Theory.note ((Binding.name "comma_crt_n3_class_eight_guarded",[]),[fact]) updated) end
end
