(* Replay checked symbolic cofactors of the immutable MDD proposal. The final
   selector port is one local list check. No complete clock is issued here. *)
structure Comma_CRT_MDD_Mux_Replay =
struct
  structure Arena = Comma_CRT_MDD_Arena
  structure Terms = Comma_CRT_MDD_Proof_Utils
  structure Requests = Table
    (type key = Arena.bind_key
     fun ord ((a,b,p),(c,d,q)) =
       prod_ord int_ord (prod_ord int_ord (list_ord (prod_ord int_ord int_ord)))
         ((a,(b,p)),(c,(d,q))))

  val natT = @{typ nat}
  val nodeT = @{typ "nat comma_crt_mdd_node"}
  val requestT = @{typ comma_crt_mdd_mux_request}
  val entryT = HOLogic.mk_prodT (natT,natT)
  val edgeT = HOLogic.mk_prodT (natT,requestT)
  fun nat n = HOLogic.mk_number natT n
  fun naturals values = HOLogic.mk_list natT (map nat values)
  fun pair left right = HOLogic.mk_prod (left,right)
  fun nat_pairs values = HOLogic.mk_list entryT (map (fn (a,b) => pair (nat a) (nat b)) values)
  fun nth_at values rowT = Const (@{const_name nth},fastype_of values --> natT --> rowT) $ values
  fun request (selector,fallback,arms) result =
    pair (nat selector) (pair (nat fallback) (pair (nat_pairs arms) (nat result)))

  fun node_shape term = (case Term.strip_comb term of
      (Const (@{const_name Comma_CRT_MDD_Leaf},_),[label]) =>
        Arena.Seed_Leaf (Terms.dest_nat "Mux leaf" natT label)
    | (Const (@{const_name Comma_CRT_MDD_Branch},_),[axis,children]) =>
        Arena.Seed_Branch (Terms.dest_nat "Mux branch axis" natT axis,
          map (Terms.dest_nat "Mux child index" natT) (HOLogic.dest_list children))
    | _ => error "Malformed mux proposal row")

  fun make name arena lthy =
    let
      val started = Time.now ()
      val radices = naturals (Arena.radices arena)
      val rows = HOLogic.dest_list (Arena.table_term arena)
      val indices = 0 upto (length rows - 1)
      val shape = Vector.fromList (map node_shape rows)
      val support_table = fold_index (fn (id,shape) => fn known =>
        let val values = (case shape of Arena.Seed_Leaf label => [label]
          | Arena.Seed_Branch (_,children) =>
              sort_distinct int_ord (maps (the o Inttab.lookup known) children))
        in Inttab.update_new (id,values) known end) (Vector.foldr op:: [] shape) Inttab.empty
      fun supported id = the (Inttab.lookup support_table id)
      val (nodes,lthy') = Comma_CRT_Balanced_Table.make (name ^ "_nodes") nodeT rows lthy
      val (labels,lthy'') = Comma_CRT_Balanced_Table.make (name ^ "_supports") @{typ "nat list"}
        (map (naturals o supported) indices) lthy'
      val ctxt = Local_Theory.target_of lthy''
      val table = #table nodes
      val root = Free ("mux_root",natT)
      val list_at = nth_at (#table labels) @{typ "nat list"}
      val support = Term.lambda root (@{term "set :: nat list \<Rightarrow> nat set"} $ (list_at $ root))
      val numbers = Comma_Entry_Arithmetic.natural_context ctxt
      val defs = @{thms comma_crt_mdd_mux_cofactor_def comma_crt_mdd_mux_pick_def
        comma_crt_mdd_mux_leaf_slot_def comma_crt_mdd_mux_table_row_def
        comma_crt_mdd_mux_descent_def comma_crt_mdd_mux_arm_edge_def
        comma_crt_mdd_node_ordered_def comma_crt_mdd_node_axis.simps
        comma_crt_mdd_node.case option.case option.inject list.size list.set list.map
        list_all_Nil_iff list_all_Cons_iff list_all2_Cons list_all2_Nil
        nth_Cons' filter.simps map_of.simps fun_upd_apply id_apply singleton_iff insert_iff empty_iff
        insert_subset empty_subsetI ball_simps Let_def}
      fun number_of id = #lookup nodes id
      fun labels_of id = #lookup labels id
      val numeric = Simplifier.add_simps
        ((#size nodes :: #size labels :: map number_of indices) @ map labels_of indices @ defs)
        numbers
      fun by_simp label simp_context goal =
        Terms.prove_exact ctxt label goal (fn _ => simp_tac simp_context 1 THEN
          (fn state => if Thm.nprems_of state = 0 then Seq.single state
            else error (label ^ " failed: " ^ Syntax.string_of_term ctxt (Thm.cprem_of state 1 |> Thm.term_of))))
      fun boolean label goal = by_simp label numeric (HOLogic.mk_Trueprop goal)
      fun ordered label predicate values =
        Terms.literal_list_all ctxt label predicate values
          (map (fn value => boolean label (Envir.beta_norm (predicate $ value))) values)
      val row_check = @{term comma_crt_mdd_mux_table_row} $ radices $ table $ support
      val list_bound = HOLogic.mk_eq (naturals indices,
        @{term "upt :: nat \<Rightarrow> nat \<Rightarrow> nat list"} $ nat 0 $
          (Const (@{const_name size},fastype_of table --> natT) $ table))
      val checked_extent = by_simp "mux table extent" (numeric |> Simplifier.add_simps @{thms upt_rec})
        (HOLogic.mk_Trueprop list_bound)
      val _ = Comma_Proof_Profile.report "CRT mux stage=row-check"
      val row_facts = ordered "mux table wellformed row" row_check (map nat indices)
      val _ = Comma_Proof_Profile.report "CRT mux stage=row-join"
      val wf = @{thm comma_crt_mdd_mux_table_checked(1)} OF [checked_extent,row_facts]
      val labels_exact = @{thm comma_crt_mdd_mux_table_checked(2)} OF [checked_extent,row_facts]
      val issued = Unsynchronized.ref Requests.empty
      val cache_hits = Unsynchronized.ref 0
      val closed_ports = Unsynchronized.ref 0
      val request_exact = @{term comma_crt_mdd_mux_request_exact} $ radices $ table

      fun specialize steps theorem =
        Drule.infer_instantiate ctxt
          (map (fn (name,value) => ((name,0),Thm.cterm_of ctxt value)) steps) theorem
      fun root_facts (selector,fallback,arms) result =
        [("radices",radices),("nodes",table),("selector",nat selector),("fallback",nat fallback),
         ("arms",nat_pairs arms),("result",nat result)]
      fun axis_facts axis =
        let
          val radix = nth (Arena.radices arena) axis
          val at = nth_at radices natT $ nat axis
          val len = Const (@{const_name size},fastype_of radices --> natT) $ radices
        in (radix,
          boolean "mux axis bound" (Terms.mk_less (nat axis) len),
          boolean "mux axis positive" (Terms.mk_less (nat 0) at)) end
      fun exact_request key result fact =
        let val body = request_exact $ request key result
        in Terms.prove_exact ctxt "mux request representation" (HOLogic.mk_Trueprop body)
          (fn context =>
            simp_tac (put_simpset HOL_basic_ss context |> Simplifier.add_simps
              @{thms comma_crt_mdd_mux_request_exact_def prod.case}) 1 THEN
            SOLVED' (resolve_tac context [fact]) 1)
        end

      fun check reserve description =
        let
          val {key,result,step,...} = Arena.bind_witness arena description
        in case Requests.lookup (!issued) key of
          SOME fact => (cache_hits := !cache_hits+1; fact)
        | NONE =>
            let
              val _ = reserve ()
              val fact = replay reserve key result step
              val _ = issued := Requests.update_new (key,fact) (!issued)
            in fact end
        end

      and replay reserve (key as (selector,fallback,arms)) result step =
        (case step of Arena.Bind_Leaf payload =>
          let
            val bound = boolean "mux selector bound" (Terms.mk_less (nat selector)
              (Const (@{const_name size},fastype_of table --> natT) $ table))
            val leaf = number_of selector RS @{thm meta_eq_to_obj_eq}
            val expected = @{term comma_crt_mdd_mux_pick} $ nat fallback $ nat_pairs arms $
              (@{term "Some :: nat \<Rightarrow> nat option"} $ nat payload)
            val selection = boolean "mux selected literal" (HOLogic.mk_eq (nat result,expected))
            val closed = @{thm comma_crt_mdd_mux_literal} OF [bound,leaf,selection]
          in exact_request key result closed end
        | Arena.Bind_Selected_Leaf_Branch (axis,_) =>
          let
            val (radix,bound,positive) = axis_facts axis
            val slots = map nat (0 upto (radix-1))
            val check_slot = @{term comma_crt_mdd_mux_leaf_slot} $ table $ nat axis $
              nat selector $ nat fallback $ nat_pairs arms $ nat result
            val local_rows = ordered "mux final selector port" check_slot slots
            val rule = specialize (("axis",nat axis) :: root_facts key result)
              @{thm comma_crt_mdd_mux_last_port}
            val finalized = by_simp "mux final selector port range"
              (numeric |> Simplifier.add_simps (local_rows :: @{thms upt_rec}))
              (nth (Thm.prems_of rule) 3)
            val closed = rule OF [wf,bound,positive,finalized]
            val _ = closed_ports := !closed_ports+1
          in exact_request key result closed end
        | Arena.Bind_Branch (axis,children) =>
          let
            val (radix,bound,positive) = axis_facts axis
            val child_data = map (Arena.bind_witness arena) children
            val pairs = map_index (fn (i,({key,result,...}: Arena.bind_witness)) =>
              pair (nat i) (request key result)) child_data
            val requests = map (snd o HOLogic.dest_prod) pairs
            val checked = map (check reserve) children
            val child_facts = Terms.literal_list_all ctxt "mux checked children" request_exact requests checked
            val descent = @{term comma_crt_mdd_mux_descent} $ table $ support $ nat axis $
              (request key result)
            val transition = ordered "mux symbolic child cofactor" descent pairs
            val edges = HOLogic.mk_list edgeT pairs
            val rule = specialize [("radices",radices),("nodes",table),("support",support),
              ("axis",nat axis),("parent",request key result),("edges",edges)]
              @{thm comma_crt_mdd_mux_branch_indexed}
            val keys = by_simp "mux ordered child keys"
              (numeric |> Simplifier.add_simps @{thms upt_rec}) (nth (Thm.prems_of rule) 4)
            val bodies = by_simp "mux ordered checked children"
              (put_simpset HOL_basic_ss ctxt |>
                Simplifier.add_simps (child_facts :: @{thms list.map snd_conv}))
              (nth (Thm.prems_of rule) 6)
          in rule OF [wf,labels_exact,bound,positive,keys,transition,bodies] end)
      fun node_bound id =
        boolean "mux node bound" (Terms.mk_less (nat id)
          (Const (@{const_name size},fastype_of table --> natT) $ table))
      fun selected_edge clock masks axis root child =
        let
          val guard = Comma_CRT_Guarded_Cofactor.guard masks
          val width = nth (Arena.radices arena) axis
          val selected = nth masks axis
          val indices = filter (fn slot => IntInf.andb (IntInf.fromInt selected,
             IntInf.<< (1,Word.fromInt slot)) <> 0) (0 upto (width-1))
          val _ = if null indices then error "Mux cofactor has an empty physical port" else ()
          val rule = specialize [("radices",radices),("nodes",table),("axis",nat axis),
            ("masks",guard),("slots",naturals indices),("root",nat root),("child",nat child),
            ("c",clock)] @{thm comma_crt_mdd_mux_guarded_edge}
          val axis_bound = by_simp "mux typed axis bound" numeric (nth (Thm.prems_of rule) 1)
          val lane_match = by_simp "mux typed lane mask" numeric (nth (Thm.prems_of rule) 2)
          val predicate = Term.strip_comb (HOLogic.dest_Trueprop (nth (Thm.prems_of rule) 3))
            |> snd |> hd
          val slots = ordered "mux typed slot binding" predicate (map nat indices)
        in rule OF [wf,axis_bound,lane_match,slots] end
      val _ = writeln ("CRT mux table rows=" ^ Int.toString (length rows) ^
        " elapsed_ms=" ^ LargeInt.toString (Time.toMilliseconds (Time.- (Time.now (),started))))
    in ({check=check,table=table,wellformed=wf,support=labels_exact,radices=radices,
      lookup=number_of,bound=node_bound,selected_edge=selected_edge,
      stats=fn () => {claims=Requests.size (!issued),hits= !cache_hits,last_ports= !closed_ports}},lthy'')
    end
end
