(* One source-owned, key-free payload table with checked on-demand row reads. *)
structure Comma_CRT_Indexed_Future_Payloads =
struct
  open Comma_CRT_Proposals
  structure Graph = Comma_CRT_Future_Class_Graph_Verifier
  structure Proof_Utils = Comma_CRT_MDD_Proof_Utils

  type row_receipt =
    {row: Graph.row, payload: term, indexed: thm, label: thm,
     class: thm, children: thm}

  type api =
    {digests: string list, payloads: term, rows: term, count: int, size: thm,
     get_row: Proof.context -> int -> row_receipt}

  type stored =
    {digests: string list, payloads: term, rows: term, count: int,
     size: thm, lookup: int -> thm, typed_rows: Graph.row Vector.vector}

  structure Data = Theory_Data
  (
    type T = stored option
    val empty = NONE
    fun merge (NONE,right) = right
      | merge (left,NONE) = left
      | merge (SOME left,SOME right) =
          if #digests left = #digests right andalso
              #payloads left aconv #payloads right andalso
              #rows left aconv #rows right andalso #count left = #count right
          then SOME left
          else error "Cannot merge different indexed CRT class payload tables"
  )

  val natT = @{typ nat}
  val payloadT = @{typ comma_future_indexed_action_payload}
  val rowT = @{typ "nat comma_future_labeled_class_row"}
  val optionRowT = Type (@{type_name option},[rowT])
  fun nat n = Comma_CRT_Proposals.nat n

  fun child_slots Graph.No_Children =
        HOLogic.mk_prod (Graph.nat_option NONE,Graph.nat_option NONE)
    | child_slots (Graph.Ordered_Children (north,zero)) =
        HOLogic.mk_prod (Graph.nat_option (SOME north),Graph.nat_option (SOME zero))

  fun payload_term (row: Graph.row) =
    let
      val label = HOLogic.mk_prod (nat (#height row),terminal (#terminal row))
      val live = if #live row then @{term True} else @{term False}
      val slots = child_slots (#children row)
    in HOLogic.mk_prod (label,HOLogic.mk_prod (live,slots)) end

  fun list_field name fields =
    (case field name fields of Items rows => rows
      | _ => error ("Indexed future payload field is not a list: " ^ name))

  fun issue_row (stored: stored) ctxt cid =
    let
      fun checkpoint stage = Comma_Proof_Profile.report
        ("Indexed future payload row=" ^ Int.toString cid ^ " stage=" ^ stage)
      val source = Comma_CRT_Real_Head_Inputs.require (Proof_Context.theory_of ctxt)
      val _ = if #digests source = #digests stored then ()
        else error "Indexed future payload request belongs to another source proposal"
      val count = #count stored
      val _ = if cid >= 0 andalso cid < count then ()
        else error "Indexed future class request is outside the admitted payload table"
      val row = Vector.sub (#typed_rows stored,cid)
      val _ = if #key row = cid then ()
        else error "Indexed future class row lost its proposal address"
      val payload = payload_term row
      val table = #payloads stored
      val table_size = Const (@{const_name size},fastype_of table --> natT) $ table
      val table_length =
        Term.head_of @{term "length ([] :: comma_future_indexed_action_payload list)"} $ table
      val index = nat cid
      val _ = checkpoint "numeric-bound-start"
      val numeric_bound = Proof_Utils.prove_exact ctxt "indexed class numeric bound"
        (HOLogic.mk_Trueprop (HOLogic.mk_binrel @{const_name less} (index,nat count)))
        (fn proof_ctxt => Arith_Data.arith_tac proof_ctxt 1)
      val index_bound = Proof_Utils.prove_exact ctxt "indexed class table bound"
        (HOLogic.mk_Trueprop (HOLogic.mk_binrel @{const_name less} (index,table_size)))
        (fn proof_ctxt =>
          let
            val size_fact = Thm.transfer (Proof_Context.theory_of proof_ctxt) (#size stored)
          in Method.insert_tac proof_ctxt [size_fact,numeric_bound] 1 THEN
            asm_full_simp_tac proof_ctxt 1 end)
      val lookup_bound = Proof_Utils.prove_exact ctxt "indexed class list bound"
        (HOLogic.mk_Trueprop (HOLogic.mk_binrel @{const_name less} (index,table_length)))
        (fn proof_ctxt => Method.insert_tac proof_ctxt [index_bound] 1 THEN
          asm_full_simp_tac proof_ctxt 1)
      val _ = checkpoint "numeric-bound-complete"
      val _ = checkpoint "balanced-index-read-start"
      val selected = Thm.transfer (Proof_Context.theory_of ctxt) ((#lookup stored) cid)
      val _ = checkpoint "balanced-index-read-complete"
      val lookup_const = Const (@{const_name comma_future_indexed_action_lookup},
        fastype_of table --> natT --> optionRowT)
      val action_row = Const (@{const_name comma_future_indexed_action_row},
        natT --> payloadT --> rowT) $ index $ payload
      val action_row_conversion = Simplifier.rewrite
        (put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps
          [@{thm comma_future_indexed_action_row_def}])
        (Thm.cterm_of ctxt action_row)
      val action_row_value = Thm.term_of (Thm.rhs_of action_row_conversion)
      val some_const = Const (@{const_name Some},rowT --> optionRowT)
      val selected_row = Thm.combination
        (Thm.reflexive (Thm.cterm_of ctxt (Const (@{const_name comma_future_indexed_action_row},
          natT --> payloadT --> rowT) $ index))) selected
      val selected_action = Thm.transitive selected_row action_row_conversion
      val selected_some = Thm.combination
        (Thm.reflexive (Thm.cterm_of ctxt some_const)) selected_action
      val selected_some_object = selected_some RS @{thm meta_eq_to_obj_eq}
      val range_lookup = @{thm comma_future_indexed_action_lookup_in_range} OF [lookup_bound]
      val indexed_proof = @{thm trans} OF [range_lookup,selected_some_object]
      val some_row = some_const $ action_row_value
      val indexed_goal = HOLogic.mk_Trueprop
        (HOLogic.mk_eq (lookup_const $ table $ index,some_row))
      val _ = checkpoint "indexed-receipt-start"
      val indexed = Proof_Utils.prove_exact ctxt "single indexed future row receipt"
        indexed_goal (fn _ => resolve_tac ctxt [indexed_proof] 1)
      val _ = checkpoint "indexed-receipt-complete"
      val label = @{thm comma_future_indexed_action_lookup_receivers(1)} OF [indexed]
      val class = @{thm comma_future_indexed_action_lookup_receivers(2)} OF [indexed]
      val _ = checkpoint "label-class-projection-complete"
      val rows = #rows stored
      val graph_rows = @{term "comma_future_labeled_graph_rows ::
        nat comma_future_labeled_class_row list \<Rightarrow> nat comma_future_class_row list"} $ rows
      val children_const = Const (@{const_name comma_future_class_children},
        fastype_of graph_rows --> natT --> HOLogic.mk_prodT
          (@{typ "nat option"},@{typ "nat option"}))
      val expected_slots = child_slots (#children row)
      val children_goal = HOLogic.mk_Trueprop
        (HOLogic.mk_eq (children_const $ graph_rows $ index,expected_slots))
      val children = Proof_Utils.prove_exact ctxt "indexed ordered child receipt"
        children_goal (fn proof_ctxt =>
          let
            val child_ss = proof_ctxt |> Simplifier.add_simps
              [@{thm comma_future_class_children_def},class]
          in asm_full_simp_tac child_ss 1 end)
      val _ = checkpoint "ordered-child-projection-complete"
      val _ = Proof_Utils.ensure_closed_context ctxt "indexed class label receipt" label
      val _ = Proof_Utils.ensure_closed_context ctxt "indexed class state receipt" class
      val _ = Proof_Utils.ensure_closed_context ctxt "indexed ordered child receipt" children
    in {row=row,payload=payload,indexed=indexed,label=label,class=class,children=children} end

  fun publish lthy digests proposal =
    let
      val fields = (case proposal of Object fields => fields
        | _ => error "Indexed future payload owner needs the typed source proposal")
      val declarations = list_field "classes" fields
      val (typed,_,_) = Graph.typed_rows declarations
      val payloads_list = map payload_term typed
      val _ = if not (null payloads_list) andalso
          List.all (fn payload => fastype_of payload = payloadT andalso
            Comma_CRT_MDD_Proof_Utils.closed payload) payloads_list
        then () else error "Indexed future payload parser changed the typed row contract"
      val (table,lthy') = Comma_CRT_Balanced_Table.make
        "comma_crt_future_indexed_payloads" payloadT payloads_list lthy
      val ctxt = Local_Theory.target_of lthy'
      val payloads = #table table
      val rows = @{term comma_future_indexed_action_rows} $ payloads
      val _ = if fastype_of rows = @{typ "nat comma_future_labeled_class_row list"}
        then () else error "Indexed future row projection has the wrong type"
      val stored: stored = {digests=digests,payloads=payloads,rows=rows,
        count=length typed,size= #size table,lookup= #lookup table,
        typed_rows=Vector.fromList typed}
      val thy = Proof_Context.theory_of ctxt
      val _ = (case Data.get thy of
          NONE => ()
        | SOME _ => error "Indexed future payload owner was already published")
      val updated = Local_Theory.background_theory (Data.put (SOME stored)) lthy'
      val api: api = {digests=digests,payloads=payloads,rows=rows,count=length typed,
        size= #size table,get_row=fn request_ctxt => fn cid =>
          issue_row stored request_ctxt cid}
    in (api,updated) end

  fun require thy =
    (case Data.get thy of
      NONE => error "Missing indexed future payload publication"
    | SOME stored =>
        let
          val source = Comma_CRT_Real_Head_Inputs.require thy
          val _ = if #digests source = #digests stored then ()
            else error "Indexed future payload table has stale source ownership"
        in
          {digests= #digests stored,payloads= #payloads stored,rows= #rows stored,
           count= #count stored,size=Thm.transfer thy (#size stored),
           get_row=fn ctxt => fn cid => issue_row stored ctxt cid}: api
        end)
end
