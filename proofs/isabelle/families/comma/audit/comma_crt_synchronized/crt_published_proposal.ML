(* Optional balanced publication for typed guarded readers. *)
structure Comma_CRT_Published_Proposals =
struct
  open Comma_CRT_Proposals

  (* Publish one balanced table per typed axis layer, reusing the shared
     selected-list proof when an edge actually needs its reader equation. *)
  fun materialize_definitions lthy max_nodes declarations =
    let
      val ctxt = Local_Theory.target_of lthy
      val parsed = materialize ctxt max_nodes declarations
      val ordered = Inttab.dest parsed
      val literals = map_filter (fn (id,node: node) =>
        (case #shape node of Literal _ => SOME (id,node) | _ => NONE)) ordered
      fun group sort axis (known,theory) =
        let
          val current = Local_Theory.target_of theory
          fun in_group (_,node: node) = #kind node = sort andalso
            (case #shape node of Decision (a,_) => a = axis | _ => false)
          val nodes = filter in_group ordered
          fun branch (_,node: node) =
            (case #shape node of Decision (_,links) =>
              Thm.term_of (build_choice current axis sort
                (map (fn (mask,child) => (mask,child,get known child)) links))
            | _ => error "A named decision layer contains a literal")
          fun name Selector = "selector" | name Control = "control" | name Summary = "summary"
        in if null nodes then (known,theory)
          else
            let
              val (table,updated) = Comma_CRT_Balanced_Table.make
                ("crt_" ^ name sort ^ "_layer_" ^ Int.toString axis) (read_type sort)
                (map branch nodes) theory
              val target = Local_Theory.target_of updated
              val nth = Const (@{const_name nth}, HOLogic.listT (read_type sort) -->
                @{typ nat} --> read_type sort) $ #table table
              fun install (index,(id,node: node)) =
                let
                  val read = Thm.cterm_of target (nth $ nat index)
                  val proof = Lazy.lazy (fn () => #lookup table index)
                in Inttab.update_new (id,{id=id,kind=sort,shape= #shape node,
                  read=read,definition=SOME proof}: node) end
            in (fold_index install nodes known,updated) end
        end
      fun layer axis = fold (fn sort => group sort axis) [Selector,Control,Summary]
    in fold layer (rev (0 upto (length domains - 1))) (Inttab.make literals,lthy) end

end
