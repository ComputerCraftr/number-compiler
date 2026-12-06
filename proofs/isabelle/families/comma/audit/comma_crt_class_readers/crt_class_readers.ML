(* One fixed dispatcher makes the parent selector and both ordered receiving
   selectors refer to the same typed proposal. Its lookups are not row proofs. *)
structure Comma_CRT_Class_Readers =
struct
  open Comma_CRT_Proposals
  structure Head = Comma_CRT_Boundary_Head_Adapter
  structure Source = Comma_CRT_Source_Partition
  structure Physical = Comma_CRT_Source_Head_Projection

  type head = {side: Source.boundary_side, digit: int, root: int, lookup: thm}
  type readers = {graph: node Inttab.table, read: term, heads: head list}

  structure Data = Theory_Data
  (
    type T = readers option
    val empty = NONE
    fun merge (first: T,second: T) =
      (case (first,second) of
        (NONE,right) => right
      | (left,NONE) => left
      | (SOME left,SOME right) =>
          if #read left aconv #read right then SOME left
          else error "Cannot merge different Future class reader registries")
  )

  fun require thy =
    (case Data.get thy of SOME registry => registry
      | NONE => error "Missing Future class reader registry")

  fun select ({heads,...}: readers) side digit =
    (case find_first (fn (head: head) => #side head = side andalso #digit head = digit) heads of
      SOME head => head | NONE => error "Future class reader head is not admitted")

  fun side_name Source.North = "N" | side_name Source.Zero = "Z"

  fun selector graph ({side,digit,...}: Head.head,
        Items [String kind,Number pos,source,Number _,Number root]) =
        if kind = side_name side andalso pos = digit andalso Head.matches side digit source
          andalso #kind (get graph root) = Selector then root
        else error "Future selector belongs to a foreign head or output type"
    | selector _ _ = error "Malformed Future selector row"

  fun list_field name fields =
    (case field name fields of Items xs => xs | _ => error ("Malformed Future " ^ name))

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val thy = Proof_Context.theory_of ctxt
      val {heads,...} = Comma_CRT_Future_Head_Registry.require thy
      val {proposal,...} = Comma_CRT_Real_Head_Inputs.require thy
      val fields = (case proposal of Object xs => xs | _ => error "Malformed Future proposal")
      val declarations = list_field "readers" fields
      val _ = if length heads = length declarations then ()
        else error "Future selector heads do not cover the checked source heads"
      val (graph,updated) = Comma_CRT_Published_Proposals.materialize_definitions
        lthy 10000 (list_field "nodes" fields)
      val qualified = map (fn (head,declaration) =>
        (head,selector graph (head,declaration))) (heads ~~ declarations)
      fun term ({side,digit,...}: Head.head,root) =
        HOLogic.mk_prod (HOLogic.mk_prod (Physical.kind_term side,nat digit),
          Thm.term_of (#read (get graph root)))
      val row_type = (case @{typ comma_crt_head_classes} of
        Type (@{type_name list},[element]) => element
        | _ => error "Future class heads must be a list")
      val rows = HOLogic.mk_list row_type (map term qualified)
      val ((local_rows,(_,local_def)),defined) = Local_Theory.define
        ((Binding.name "comma_crt_head_class_rows",NoSyn),((Binding.empty,[]),rows)) updated
      val target = Local_Theory.target_morphism defined
      val context = Local_Theory.target_of defined
      val table = Morphism.term target local_rows
      val definition = Morphism.thm target local_def
      val read = @{term "comma_crt_registered_head_reader :: comma_crt_head_classes \<Rightarrow>
        comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> nat option"} $ table
      val (key_type,read_type) = HOLogic.dest_prodT row_type
      val option_type = Type (@{type_name option},[read_type])
      val map_lookup = Const (@{const_name map_of},
        @{typ comma_crt_head_classes} --> key_type --> option_type) $ table
      val some = Const (@{const_name Some},read_type --> option_type)
      fun membership left right =
        Goal.prove context [] [] (HOLogic.mk_Trueprop (HOLogic.mk_eq (map_lookup $ left,right)))
          (fn {context,...} =>
            let val exact = context |> Simplifier.add_simps [definition]
            in SOLVED' (simp_tac exact) 1 end)
      fun checked ({side,digit,...}: Head.head,root) =
        let
          val head_term = Physical.kind_term side
          val d = nat digit
          val selected = Thm.term_of (#read (get graph root))
          val bound = membership (HOLogic.mk_prod (head_term,d)) (some $ selected)
          val lookup = @{thm comma_crt_registered_head_reader_on_row} OF [bound]
        in {side=side,digit=digit,root=root,lookup=lookup}: head end
      val checked_heads = map checked qualified
      val outside = membership (HOLogic.mk_prod (@{term Comma_N},nat 1))
        (Const (@{const_name None},option_type))
      val proofs = outside :: map #lookup checked_heads
      val registered = {graph=graph,read=read,heads=checked_heads}: readers
      val _ = (case Exn.capture (fn () => select registered Source.North 1) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "Future selector accepted an unsupported physical head")
      val _ = (case Exn.capture (fn () => selector graph (hd heads,List.last declarations)) () of
          Exn.Exn (ERROR _) => ()
        | _ => error "Future selector accepted a different physical head")
      val _ = Comma_Proof_Profile.report ("Future selector heads=" ^ Int.toString (length checked_heads))
      val published = Local_Theory.background_theory (Data.map (fn NONE => SOME registered
        | SOME _ => error "Future class reader registry has already been published")) defined
    in #2 (Local_Theory.note ((Binding.name "comma_crt_class_head_dispatch",[]),proofs) published) end
end
