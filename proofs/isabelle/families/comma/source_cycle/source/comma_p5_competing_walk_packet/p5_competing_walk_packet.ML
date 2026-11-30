(* Untrusted ancestry, checked by exact theorem composition. *)
structure Comma_P5_Competing_Walk_Packet =
struct
  val roots = [((true,3,762),(true,2,766),259),
    ((false,4,898),(true,3,902),304),
    ((false,9,904),(true,5,908),306),
    ((true,9,917),(true,8,0),311),
    ((true,5,884),(true,8,884),297),
    ((true,5,914),(true,9,915),309),
    ((false,8,1),(false,2,10),313),
    ((true,5,834),(false,3,835),280)]
  val edges = [((true,2,766),(false,8,768)),
    ((true,3,902),(true,3,904)),
    ((true,5,908),(false,9,1)),
    ((true,8,0),(true,9,6)),
    ((true,8,0),(false,9,6)),
    ((true,8,884),(true,3,886)),
    ((true,9,915),(false,9,918)),
    ((false,3,835),(false,5,836)),
    ((true,3,886),(true,5,886)),
    ((true,3,904),(true,5,904)),
    ((true,3,904),(false,5,904)),
    ((false,5,836),(false,2,839)),
    ((false,8,768),(true,6,770)),
    ((false,9,1),(true,5,5)),
    ((false,9,1),(false,5,5)),
    ((false,9,918),(false,3,920)),
    ((true,5,886),(false,3,896)),
    ((true,5,904),(false,9,911)),
    ((true,6,770),(false,7,772)),
    ((false,2,839),(true,2,842)),
    ((false,3,920),(true,3,922)),
    ((false,5,904),(true,4,907)),
    ((false,5,904),(false,4,907)),
    ((true,2,842),(false,5,845)),
    ((true,3,922),(true,5,922)),
    ((true,4,907),(false,2,918)),
    ((false,3,896),(true,8,898)),
    ((false,4,907),(true,6,908)),
    ((false,7,772),(true,2,775)),
    ((false,9,911),(false,2,914)),
    ((true,2,775),(false,8,775)),
    ((true,5,922),(false,6,2)),
    ((true,6,908),(true,6,910)),
    ((true,6,908),(false,6,910)),
    ((true,8,898),(true,4,910)),
    ((false,2,914),(true,6,920)),
    ((false,2,914),(false,6,920)),
    ((false,2,918),(true,6,918)),
    ((false,5,845),(true,3,847)),
    ((true,3,847),(false,5,847)),
    ((true,4,910),(false,4,911)),
    ((true,6,910),(false,8,918)),
    ((true,6,918),(true,5,921)),
    ((true,6,920),(true,7,921)),
    ((false,6,2),(true,7,5)),
    ((false,6,2),(false,7,5)),
    ((false,6,910),(false,5,918)),
    ((false,6,920),(false,8,922)),
    ((false,8,775),(false,2,782)),
    ((true,5,921),(true,6,5)),
    ((true,5,921),(false,6,5)),
    ((true,7,921),(true,5,9)),
    ((true,7,921),(false,5,9)),
    ((false,2,782),(true,9,782)),
    ((false,4,911),(false,4,912)),
    ((false,5,847),(true,9,848)),
    ((false,5,918),(false,9,922)),
    ((false,8,918),(true,6,922)),
    ((false,8,922),(true,2,0)),
    ((false,8,922),(false,2,0)),
    ((true,2,0),(false,2,1)),
    ((true,6,922),(true,6,923)),
    ((true,9,782),(false,9,783)),
    ((true,9,848),(false,6,850)),
    ((false,2,0),(true,6,0)),
    ((false,4,912),(true,7,915)),
    ((false,9,922),(true,9,7)),
    ((false,9,922),(false,9,7)),
    ((true,6,0),(true,6,1)),
    ((true,6,923),(true,5,2)),
    ((true,6,923),(false,5,2)),
    ((true,7,915),(true,4,916)),
    ((false,2,1),(false,9,3)),
    ((false,6,850),(false,8,850)),
    ((false,9,783),(false,6,797)),
    ((true,4,916),(true,3,919)),
    ((true,5,2),(true,2,5)),
    ((true,5,2),(false,2,5)),
    ((true,6,1),(true,6,4)),
    ((false,5,2),(true,9,2)),
    ((false,6,797),(false,2,798)),
    ((false,8,850),(true,9,855)),
    ((false,9,3),(true,3,18)),
    ((false,9,3),(false,3,18)),
    ((true,3,919),(true,5,919)),
    ((true,6,4),(true,6,8)),
    ((true,6,4),(false,6,8)),
    ((true,9,2),(true,2,3)),
    ((true,9,2),(false,2,3)),
    ((true,9,855),(false,5,858)),
    ((false,2,798),(true,6,798)),
    ((true,2,3),(true,8,3)),
    ((true,2,3),(false,8,3)),
    ((true,5,919),(true,9,921)),
    ((true,6,798),(true,3,804)),
    ((false,2,3),(true,3,7)),
    ((false,2,3),(false,3,7)),
    ((false,5,858),(true,7,863)),
    ((true,3,804),(true,9,806)),
    ((true,7,863),(false,8,865)),
    ((true,8,3),(true,2,17)),
    ((true,8,3),(false,2,17)),
    ((true,9,921),(false,2,923)),
    ((false,8,3),(true,4,5)),
    ((false,8,3),(false,4,5)),
    ((true,9,806),(false,3,807)),
    ((false,2,923),(true,9,923)),
    ((false,2,923),(false,9,923)),
    ((false,8,865),(true,2,868)),
    ((false,8,865),(false,2,868)),
    ((true,2,868),(false,6,873)),
    ((true,9,923),(false,4,0)),
    ((false,2,868),(true,2,871)),
    ((false,3,807),(true,9,811)),
    ((false,9,923),(false,6,3)),
    ((true,2,871),(false,8,887)),
    ((true,9,811),(true,5,815)),
    ((false,4,0),(true,7,1)),
    ((false,6,3),(true,2,4)),
    ((false,6,3),(false,2,4)),
    ((false,6,873),(true,4,875)),
    ((true,2,4),(true,2,9)),
    ((true,2,4),(false,2,9)),
    ((true,4,875),(true,9,885)),
    ((true,4,875),(false,9,885)),
    ((true,5,815),(true,3,819)),
    ((true,7,1),(true,4,3)),
    ((true,7,1),(false,4,3)),
    ((false,2,4),(true,3,5)),
    ((false,2,4),(false,3,5)),
    ((false,8,887),(false,9,899)),
    ((true,3,819),(true,8,820)),
    ((true,4,3),(true,4,8)),
    ((true,4,3),(false,4,8)),
    ((true,9,885),(false,3,888)),
    ((false,4,3),(true,8,10)),
    ((false,4,3),(false,8,10)),
    ((false,9,885),(true,7,886)),
    ((false,9,899),(true,6,901)),
    ((false,9,899),(false,6,901)),
    ((true,6,901),(false,6,902)),
    ((true,7,886),(false,6,887)),
    ((true,8,820),(false,3,822)),
    ((false,3,888),(false,7,894)),
    ((false,6,901),(true,8,901)),
    ((true,8,901),(false,2,904)),
    ((false,3,822),(false,7,828)),
    ((false,6,887),(false,9,888)),
    ((false,6,902),(false,8,902)),
    ((false,7,894),(true,4,895)),
    ((true,4,895),(true,6,898)),
    ((false,2,904),(false,9,908)),
    ((false,7,828),(false,6,830)),
    ((false,8,902),(false,4,913)),
    ((false,9,888),(true,6,895)),
    ((true,6,895),(false,4,896)),
    ((true,6,898),(true,5,899)),
    ((false,4,913),(false,8,4)),
    ((false,6,830),(false,7,831)),
    ((false,9,908),(false,6,909)),
    ((true,5,899),(false,7,903)),
    ((false,4,896),(false,2,899)),
    ((false,6,909),(true,2,913)),
    ((false,7,831),(false,9,833)),
    ((false,8,4),(true,7,11)),
    ((false,8,4),(false,7,11)),
    ((true,2,913),(false,4,918)),
    ((false,2,899),(false,2,901)),
    ((false,7,903),(false,7,908)),
    ((false,9,833),(false,6,835)),
    ((false,2,901),(false,8,906)),
    ((false,4,918),(true,8,919)),
    ((false,6,835),(true,8,835)),
    ((false,7,908),(false,3,909)),
    ((true,8,835),(true,6,837)),
    ((true,8,919),(true,4,921)),
    ((false,3,909),(false,8,910)),
    ((false,8,906),(true,4,908)),
    ((true,4,908),(true,8,908)),
    ((true,4,921),(true,3,3)),
    ((true,6,837),(false,9,840)),
    ((false,8,910),(false,4,917)),
    ((true,3,3),(true,9,5)),
    ((true,3,3),(false,9,5)),
    ((true,8,908),(false,2,909)),
    ((false,4,917),(true,7,918)),
    ((false,4,917),(false,7,918)),
    ((false,9,840),(true,9,841)),
    ((true,7,918),(true,3,1)),
    ((true,7,918),(false,3,1)),
    ((true,9,841),(true,3,842)),
    ((false,2,909),(true,3,914)),
    ((false,7,918),(false,4,920)),
    ((true,3,1),(true,5,1)),
    ((true,3,1),(false,5,1)),
    ((true,3,842),(true,4,844)),
    ((true,3,914),(false,2,915)),
    ((false,3,1),(true,6,7)),
    ((false,3,1),(false,6,7)),
    ((false,4,920),(true,2,921)),
    ((true,2,921),(false,8,921)),
    ((true,4,844),(true,4,845)),
    ((true,5,1),(false,4,4)),
    ((false,2,915),(true,2,920)),
    ((false,5,1),(true,7,4)),
    ((false,5,1),(false,7,4)),
    ((true,2,920),(true,7,923)),
    ((true,4,845),(true,6,848)),
    ((true,7,4),(true,5,6)),
    ((true,7,4),(false,5,6)),
    ((false,4,4),(true,7,6)),
    ((false,4,4),(false,7,6)),
    ((false,7,4),(true,4,10)),
    ((false,7,4),(false,4,10)),
    ((false,8,921),(false,4,2)),
    ((true,6,848),(false,5,852)),
    ((true,7,923),(true,9,0)),
    ((false,4,2),(false,7,3)),
    ((true,9,0),(false,2,2)),
    ((false,5,852),(false,7,861)),
    ((false,7,3),(true,4,6)),
    ((false,7,3),(false,4,6)),
    ((false,2,2),(true,8,5)),
    ((false,2,2),(false,8,5)),
    ((false,7,861),(true,4,864)),
    ((true,4,864),(true,2,866)),
    ((true,2,866),(true,4,870)),
    ((true,4,870),(false,3,877)),
    ((false,3,877),(true,3,890)),
    ((true,3,890),(false,2,892)),
    ((false,2,892),(true,8,894)),
    ((true,8,894),(false,8,905)),
    ((false,8,905),(true,8,911)),
    ((true,8,911),(false,9,913)),
    ((false,9,913),(true,3,915)),
    ((false,9,913),(false,3,915)),
    ((true,3,915),(true,7,916)),
    ((false,3,915),(true,2,916)),
    ((false,3,915),(false,2,916)),
    ((true,2,916),(true,3,917)),
    ((true,7,916),(false,5,917)),
    ((false,2,916),(true,2,917)),
    ((true,2,917),(true,8,923)),
    ((true,3,917),(true,8,917)),
    ((false,5,917),(false,7,919)),
    ((true,8,917),(true,8,6)),
    ((true,8,917),(false,8,6)),
    ((true,8,923),(true,3,4)),
    ((true,8,923),(false,3,4)),
    ((false,7,919),(true,2,922)),
    ((true,2,922),(true,3,2)),
    ((true,3,4),(true,5,4)),
    ((false,3,4),(true,5,8)),
    ((false,3,4),(false,5,8)),
    ((true,3,2),(true,2,7)),
    ((true,3,2),(false,2,7)),
    ((true,5,4),(true,2,6)),
    ((true,5,4),(false,2,6))]
  val targets = [(true,2,5), (true,2,6), (true,2,7), (true,2,9), (true,2,17), (true,3,5), (true,3,7), (true,3,18), (true,4,5), (true,4,6), (true,4,8), (true,4,10), (true,5,5), (true,5,6), (true,5,8), (true,5,9), (true,6,5), (true,6,7), (true,6,8), (true,7,5), (true,7,6), (true,7,11), (true,8,5), (true,8,6), (true,8,10), (true,9,5), (true,9,6), (true,9,7), (false,2,5), (false,2,6), (false,2,7), (false,2,9), (false,2,10), (false,2,17), (false,3,5), (false,3,7), (false,3,18), (false,4,5), (false,4,6), (false,4,8), (false,4,10), (false,5,5), (false,5,6), (false,5,8), (false,5,9), (false,6,5), (false,6,7), (false,6,8), (false,7,5), (false,7,6), (false,7,11), (false,8,5), (false,8,6), (false,8,10), (false,9,5), (false,9,6), (false,9,7)]
  fun publish receipts entries cycle_edges lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val nat = HOLogic.mk_number @{typ nat} o IntInf.fromInt
      fun boundary (north,digit,phase) = HOLogic.mk_prod
        ((if north then @{term Comma_N} else @{term Comma_Z}),
         HOLogic.mk_prod (nat digit,nat phase))
      fun marker key = @{term comma_marker_from_boundary} $ boundary key
      val basic = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms snd_conv}
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
        |> Simplifier.add_simps @{thms comma_marker_from_boundary.simps comma_boundary_kind.distinct snd_conv}
      fun normal th = Simplifier.full_simplify arithmetic th
      fun closed th = null (Thm.hyps_of th) andalso Thm.nprems_of th = 0 andalso
        null (Thm.tpairs_of th)
      fun trace_key th =
        let
          val fact = Conv.fconv_rule (Simplifier.rewrite basic) th
          val (_,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact))
          val (_,position,_,_) = (case args of [a,b,c,d] => (a,b,c,d)
            | _ => error "invalid issued trace arity")
          val (operator,parts) = strip_comb position
          val _ = if operator aconv @{term comma_finite_initial} then ()
            else error "invalid issued trace position"
          val q = (case parts of [x] => x | _ => error "invalid source boundary")
        in (q,fact) end
      val traces = map trace_key receipts
      fun get_trace key =
        (case filter (fn (q,_) => q aconv boundary key) traces of
          [(_,th)] => th | _ => error "missing or duplicate exact source trace")
      fun zero key =
        let val q = normal (Goal.prove ctxt [] []
          (HOLogic.mk_Trueprop (@{term comma_marker_walk} $ nat 0 $ marker key $ marker key))
          (fn _ => resolve_tac ctxt [@{thm comma_marker_walk.zero}] 1))
        in q end
      fun instantiate name value th =
        let
          val vars = Term.add_vars (Thm.prop_of th) []
          val index = (case filter (fn ((n,_),_) => n=name) vars of
            [(v,_)] => v | _ => error ("missing schematic variable " ^ name))
        in Drule.infer_instantiate ctxt [(index,Thm.cterm_of ctxt value)] th end
      fun instantiate_bool name value th =
        instantiate name (if value then @{term True} else @{term False}) th
      fun edge_walk (source,(north,_,_)) =
        let
          val rule = instantiate "q" (boundary source) @{thm comma_p5_competing_trace_walk}
            |> Simplifier.full_simplify basic
        in normal (instantiate_bool "north" north (rule OF [get_trace source])) end
      fun put (k,v) table = AList.update (op =) (k,v) table
      fun get table k = (case AList.lookup (op =) table k of SOME v => v | NONE => error "missing shared path")
      val root_paths = fold (fn (_,child,i) => put (child,(zero child,i))) roots []
      fun extend (source,child) table =
        let val (path,origin) = get table source
            val step = edge_walk (source,child)
            val result = normal (@{thm comma_marker_walk_append} OF [path,step])
            val _ = if closed result then () else error "open competing path"
        in put (child,(result,origin)) table end
      fun scope stage work = Comma_Proof_Profile.semantic_scope
        "Comma_P5_Competing_Walk_Packet" "source-point" NONE NONE stage (fn _ => work ())
      val paths = scope "competing-paths" (fn () => fold extend edges root_paths)
      val target_pairs = map (get paths) targets
      val target_walks = map fst target_pairs
      val _ = if length target_walks = 57 andalso length cycle_edges = 314 then ()
        else error "competing path or cycle receipt count changed"
      val first = (true,2,10)
      fun cycle_step edge = normal (@{thm comma_point_cycle_step_marker_walk} OF [edge])
      fun prepend edge path = normal (@{thm comma_marker_walk_append} OF [cycle_step edge,path])
      val (_,returns) = scope "cycle-returns" (fn () =>
        fold_rev (fn (i,edge) => fn (path,table) =>
          let val next = prepend edge path in (next,put (i,next) table) end)
          (map_index I cycle_edges) (zero first,[]))
      val cycle_returns = map (fn (_,_,i) => if i=313 then zero first else get returns (i+1)) roots
      val _ = if forall closed (target_walks @ cycle_returns) then () else error "open competing walk packet"
      val proposal = HOLogic.dest_eq (HOLogic.dest_Trueprop
        (Thm.prop_of @{thm comma_source_live_cycle_candidate_def})) |> snd |> HOLogic.dest_list
      fun cycle_boundary i = fst (HOLogic.dest_prod (nth proposal i))
      fun carrier q =
        let
          val valid = Goal.prove ctxt [] []
            (HOLogic.mk_Trueprop (@{term comma_boundary_valid} $ q))
            (fn _ => simp_tac (arithmetic |> Simplifier.add_simps @{thms comma_boundary_valid_def}) 1)
        in normal (@{thm comma_marker_from_valid_boundary} OF [valid]) end
      fun selected_kind q =
        let val (kind,_) = HOLogic.dest_prod q
        in if kind aconv @{term Comma_N} then true
          else if kind aconv @{term Comma_Z} then false else error "invalid cycle kind" end
      fun reject (walk,i) =
        let
          val source = cycle_boundary i
          val selected = cycle_boundary ((i+1) mod 314)
          val trace = normal (@{thm comma_p5_cycle_step_trace} OF [nth cycle_edges i])
          val rule = @{thm comma_p5_competing_cycle_exit}
            |> instantiate "q" source
            |> instantiate_bool "north" (selected_kind selected)
            |> Simplifier.full_simplify basic
          val premises = [trace, carrier selected, if i=313 then zero first else get returns (i+1),
            carrier source, walk]
          val result = fold (fn premise => fn rule => normal (rule OF [premise])) premises rule
          val _ = if closed result then () else error "open competing rejection"
        in result end
      val rejected = scope "fork-rejections" (fn () => map reject target_pairs)
      (* Inspect every published and intermediate path together so shared proof
         dependencies are traversed once, with closure checked at each edge. *)
      val audit_facts = receipts @ entries @ cycle_edges @ map (fst o snd) paths @
        map snd returns @ target_walks @ cycle_returns @ rejected
      val _ = scope "dependency-audit" (fn () =>
        if null (Thm_Deps.all_oracles audit_facts) andalso
          not (Thm_Deps.has_skip_proof audit_facts) then ()
        else error "P5 competing proof dependency audit failed")
      fun marker_of_rejection th =
        let
          val prop = HOLogic.dest_Trueprop (Thm.prop_of th) |> HOLogic.dest_not
          val (head,args) = strip_comb prop
          val _ = if head aconv @{term comma_marker_live_rep} then ()
            else error "unexpected rejection theorem"
          val pair = (case args of [arg] => arg | _ => error "unexpected rejection arity")
        in fst (HOLogic.dest_prod pair) end
      fun rejection target_marker =
        (case filter (fn th => marker_of_rejection th aconv target_marker) rejected of
          [th] => th | _ => error "missing or duplicate P5 competing rejection")
      fun number term = (case HOLogic.dest_number term of (_,n) => IntInf.toInt n)
      fun packet entry =
        let
          val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of entry))
          val _ = if head aconv @{term comma_source_point_trace} then () else error "invalid P5 entry trace"
          val (phase,position,count,terminal) = (case args of [a,b,c,d] => (a,b,c,d)
            | _ => error "invalid P5 entry trace arity")
          val (entry_head,entry_args) = strip_comb position
          val offset = (case entry_args of [one,delta,x] =>
              if one aconv nat 1 andalso delta aconv nat 0 then number x else error "invalid entry coordinates"
            | _ => error "invalid entry position")
          val _ = if entry_head aconv @{term Comma_Entry} andalso phase aconv nat 5 then ()
            else error "invalid P5 entry position or phase"
          val (terminal_head,terminal_args) = strip_comb terminal
          val children =
            if terminal_head aconv @{term Comma_Terminal_Landmine} andalso null terminal_args then []
            else if terminal_head aconv @{term Comma_Terminal_Fork} then
              let
                val digit = (case terminal_args of [d] => number d | _ => error "invalid fork digit")
                val r = (5 + number count) mod 924
                val kinds = if offset=3 then
                    if number count=5 andalso digit=2 then [false] else error "source20 fork changed"
                  else [true,false]
                fun child_marker north =
                  Thm.term_of (Thm.rhs_of (Simplifier.rewrite arithmetic
                    (Thm.cterm_of ctxt (marker (north,digit,r)))))
              in map (rejection o child_marker) kinds end
            else error "unknown P5 terminal"
        in (offset,fold_rev (fn th => fn rest => @{thm conjI} OF [th,rest])
          (entry::children) @{thm TrueI}) end
      val packet_thm = scope "exact-packet" (fn () =>
        let
          val packets = map packet entries
          val expected = HOLogic.dest_eq (HOLogic.dest_Trueprop
            (Thm.prop_of @{thm comma_p5_genuine_offsets_def})) |> snd |> HOLogic.dest_list |> map number
          val _ = if length entries=46 andalso sort int_ord (map fst packets)=sort int_ord expected then ()
            else error "P5 packet does not cover exact genuine offsets"
        in fold_rev (fn n => fn rest =>
          let val fact = (case AList.lookup (op =) packets n of SOME th => th | NONE => error "missing P5 offset")
          in @{thm conjI} OF [fact,rest] end) expected @{thm TrueI} end)
      val (_,lthy') = Local_Theory.note ((Binding.name "comma_p5_competing_target_walks",[]),target_walks) lthy
      val (_,lthy'') = Local_Theory.note ((Binding.name "comma_p5_competing_cycle_return_walks",[]),cycle_returns) lthy'
      val (_,lthy''') = Local_Theory.note ((Binding.name "comma_p5_competing_rejected",[]),rejected) lthy''
      val (_,lthy'''') = Local_Theory.note ((Binding.name "comma_p5_genuine_competing_packet",[]),[packet_thm]) lthy'''
    in lthy'''' end
end
