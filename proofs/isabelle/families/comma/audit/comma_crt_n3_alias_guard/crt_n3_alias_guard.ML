structure Comma_CRT_N3_Alias_Guard =
struct
  open Comma_CRT_Proposals
  structure Source = Comma_CRT_Source_Partition
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Compare = Comma_CRT_Summary_Compare
  structure Real = Comma_CRT_Ordered_Real_Future
  structure Row = Comma_CRT_N3_Row_Join

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
      val inputs = Real.object_fields proposal
      val heads = Real.list_field "readers" inputs
      val classes = Real.list_field "classes" inputs
      val (selectors,_) = materialize_in false ctxt 10000 (Real.list_field "nodes" inputs)
      val {graph=control,heads=admitted} = Comma_CRT_Future_Head_Registry.require thy
      val control_root = (case find_first
          (fn ({side,digit,...}: Comma_CRT_Boundary_Head_Adapter.head) =>
            side = Source.North andalso digit = 3) admitted of
          SOME head => #control head | NONE => error "Missing checked N3 control")
      fun root side digit = #selector (Real.head side digit heads)
      val (p3,p5,z5) = (root "N" 3,root "N" 5,root "Z" 5)
      fun reader arena key = Thm.term_of (#read (get arena key))
      val selected_now = reader selectors p3
      val (receiving,receiver_def,updated) =
        Row.define_class_reader "comma_crt_n3_alias_class_reader" 5
          (selected_now,reader selectors p5,reader selectors z5) lthy
      val context = Local_Theory.target_of updated
      val checked7 = @{thms comma_future_dead_scoped_7}
      val checked8 = @{thms comma_future_dead_scoped_8}
      val rows = Row.row_term (hd checked8)
      val _ = if rows aconv Row.row_term (hd checked7) then ()
        else error "N3 guarded aliases have different checked class tables"
      val clk = Compare.clock
      val north = @{term Comma_N}
      val zero = @{term Comma_Z}
      val summary = Free ("summary",@{typ "comma_summary_clock \<Rightarrow> nat \<Rightarrow>
        nat \<times> comma_decade_terminal"})
      val controls = @{term comma_crt_checked_head_controls}
      val actual_control = reader control control_root
      val output = @{term "\<lambda>read summary kind (digit::nat) c.
        if kind = Comma_N \<and> digit = 3 then
          (case read c of None \<Rightarrow> None
            | Some action \<Rightarrow> comma_crt_boundary_summary summary c action)
        else None"} $ actual_control $ summary |> Envir.beta_norm
      val mask = [2,2,16,168]
      val work = Unsynchronized.ref 0
      fun reserve () =
        if !work < 250 then work := !work+1 else error "N3 joined responses exceed the proof budget"
      val guard_proof = Cofactor.make_weaken context
      val stop = materialize context 1 [Items [String "stop",Number 5]]
      val checked_control = #proof (Compare.compare_counted reserve context mask I
        {arena=control,id=control_root,receiving=false} {arena=stop,id=0,receiving=false})
      val output_value = @{term "Some (0::nat,Comma_Terminal_Fork 5)"}
      val output_equals = lambda clk (HOLogic.mk_eq (output $ north $ nat 3 $ clk,output_value))
      val checked_output = Compare.prove_here context mask output_equals (fn {context,prems} =>
        let val exact = context |> Simplifier.add_simps
          [checked_control OF prems,@{thm comma_crt_boundary_summary.simps(1)}]
        in SOLVED' (simp_tac exact) 1 end)
      val ports = Comma_CRT_Ordered_Future_Ports.make context selectors reserve
      fun instantiate ctx pairs theorem =
        Drule.infer_instantiate ctx
          (map (fn (key,value) => ((key,0),Thm.cterm_of ctx value)) pairs) theorem
      fun row key =
        let
          val checked = (case key of 7 => checked7 | 8 => checked8
            | _ => error "N3 cofactor selects a class outside the authorized alias scope")
          val parsed = Comma_CRT_Future_Class_Graph_Verifier.parse_row key (nth classes key)
          val slots = @{thm comma_crt_n3_checked_slots} OF [nth checked 1]
        in {key= #key parsed,height= #height parsed,terminal= #terminal parsed,
          children=Comma_CRT_Future_Class_Graph_Verifier.slots (#children parsed),
          label=hd checked,slots=slots}: Comma_CRT_Full_Head_Compiler.checked_row end
      fun output_fact box height terminal =
        if (height,terminal) = (0,5) then guard_proof box mask output_equals checked_output
        else error "N3 guarded compiler rejected a changed output"
      fun port_facts box height digit near far =
        if height <> 0 orelse digit <> 5 orelse near <> 0 then
          error "N3 guarded compiler rejected changed ports"
        else
          let
            val available = ports box height (p5,near) (z5,far)
            val shift = @{term comma_crt_shifted_clock} $
              HOLogic.mk_number @{typ int} height $ clk
            fun one side expected fact =
              let
                val result = Const (@{const_name Some}, @{typ nat} --> @{typ "nat option"}) $ nat expected
                val proposition = lambda clk (HOLogic.mk_eq (receiving $ side $ nat digit $ shift,result))
              in Compare.prove_here context box proposition (fn {context,prems} =>
                let val receive = put_simpset HOL_basic_ss context |> Simplifier.add_simps
                  ([receiver_def,fact OF prems] @
                   @{thms if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
                     num.simps simp_thms comma_boundary_kind.distinct})
                in SOLVED' (simp_tac receive) 1 end) end
          in {north=one north near (#1 (#north available)),
              zero=one zero far (#1 (#zero available))} end
      val check = Comma_CRT_Full_Head_Compiler.make context selectors rows receiving output
        north 3 p3 250 row output_fact port_facts
      fun reject name action = (case Exn.capture action () of
          Exn.Exn (ERROR _) => () | Exn.Exn failure => Exn.reraise failure
        | _ => error ("N3 guarded compiler accepted " ^ name))
      val _ = reject "changed output" (fn () => output_fact mask 1 5)
      val _ = reject "changed north port" (fn () => port_facts mask 0 5 1 2427)
      val {proof,issued,reused} = check mask
      val phase = Free ("phase",@{typ nat})
      val physical_clock = @{term comma_summary_clock_of} $ phase
      val inside = HOLogic.mk_Trueprop (HOLogic.mk_mem
        (physical_clock,@{term comma_crt_box} $ Cofactor.guard mask))
      val actual = instantiate context [("crt_clock",physical_clock)] proof
      val bridge = instantiate context [("selector",selected_now),("rows",rows),
        ("receiving",receiving),("output",output),("kind",north),("digit",nat 3),("phase",phase)]
        @{thm comma_crt_guarded_row_binding}
      val whole = Goal.prove context ["phase","summary"] [inside] (Thm.concl_of bridge)
        (fn {context,prems} => resolve_tac context [bridge] 1 THEN
          SOLVED' (simp_tac (context |> Simplifier.add_simp receiver_def)) 1 THEN
          resolve_tac context [actual OF prems] 1)
      val q = HOLogic.mk_prod (north,HOLogic.mk_prod (nat 3,phase))
      val valid = HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ q)
      val source_control = @{term comma_crt_source_control_reader} $ controls
      val previous_output = @{term comma_crt_source_output_reader} $ summary $ controls
      val source_rule = instantiate context [("summary",summary),("control",source_control),
        ("old",previous_output),("new",output),("kind",north),("digit",nat 3),
        ("read",actual_control),("p",phase)] @{thm comma_crt_transport_verified_output}
      val chart = the_single (Comma_CRT_Physical_Head_Readout.issue context [(Source.North,3)])
      val physical = instantiate context [("crt_phase",phase)] chart
      val projected = Goal.prove context ["phase","summary"] [valid] (Thm.concl_of source_rule)
        (fn {context,prems} =>
          let val source = instantiate context [("summary",summary),("q",q)]
                @{thm comma_crt_source_head_projection} OF prems
          in resolve_tac context [source_rule] 1 THEN resolve_tac context [source] 1 THEN
            resolve_tac context [physical] 1 THEN SOLVED' (simp_tac context) 1 end)
      val _ = Comma_Proof_Profile.report ("N3 joined class nodes=" ^ Int.toString issued ^
        " reused=" ^ Int.toString reused ^ " receiver_work=" ^ Int.toString (!work))
      val _ = (case Exn.capture check [2,2,16,232] of
          Exn.Exn (ERROR message) =>
            if message = "N3 cofactor selects a class outside the authorized alias scope"
            then () else error ("N3 foreign guard refusal: " ^ message)
        | _ => error "N3 guarded alias accepted a different source class")
    in #2 (Local_Theory.note ((Binding.name "comma_crt_n3_output_alias_guard",[]),[whole,projected]) updated) end
end
