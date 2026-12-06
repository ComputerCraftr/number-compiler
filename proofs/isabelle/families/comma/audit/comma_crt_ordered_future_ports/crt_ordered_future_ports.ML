(* Both ordered receiver obligations are pulled back through the same
   exact source box. Branch comparison remains owner-scoped. *)
structure Comma_CRT_Ordered_Future_Ports =
struct
  open Comma_CRT_Proposals
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Compare = Comma_CRT_Summary_Compare
  structure Reader_Key = Table (type key = int * int val ord = prod_ord int_ord int_ord)
  val clock = Free ("crt_clock",clockT)

  fun rotate delta masks =
    let
      val _ = Cofactor.guard masks
      fun axis (domain,mask) =
        fold (K (Cofactor.advance_mask domain)) (1 upto (delta mod domain)) mask
    in map axis (domains ~~ masks) end

  fun make ctxt graph reserve =
    let
      val readers = Unsynchronized.ref Reader_Key.empty
      val clock_set = @{term comma_crt_box}

      fun receiver root label =
        (case Reader_Key.lookup (!readers) (root,label) of
          SOME check => check
        | NONE =>
            let
              val read = get graph root
              val _ = if #kind read = Selector andalso 0 <= label then ()
                else error "Ordered future port needs an admitted class reader"
              val literal = materialize ctxt 1 [Items [String "residue",Number label]]
              val active = {arena=graph,id=root,receiving=false}: Compare.reader
              val expected = {arena=literal,id=0,receiving=false}: Compare.reader
              val check = Compare.make_counted reserve ctxt I active expected
              val _ = readers := Reader_Key.update_new ((root,label),check) (!readers)
            in check end)

      fun certify masks delta (north_root,north_label) (zero_root,zero_label) =
        let
          val shifted = rotate delta masks
          val input_ports = Cofactor.guard masks
          val target_ports = Cofactor.guard shifted
          val delta_term = HOLogic.mk_number @{typ int} delta
          val input_box = clock_set $ input_ports
          val target_box = clock_set $ target_ports
          val shift = @{term comma_crt_shifted_clock} $ delta_term $ clock
          val rule = Drule.infer_instantiate ctxt
            [(("input",0),Thm.cterm_of ctxt input_ports),
             (("receiving",0),Thm.cterm_of ctxt target_ports),
             (("delta",0),Thm.cterm_of ctxt delta_term)]
            @{thm comma_crt_ordered_port_box}
          val inside = Goal.prove ctxt ["crt_clock"]
            [HOLogic.mk_Trueprop (HOLogic.mk_mem (clock,input_box))]
            (HOLogic.mk_Trueprop (HOLogic.mk_mem (shift,target_box)))
            (fn {context,prems} =>
              let
                val solve = context |> Simplifier.add_simps
                  @{thms comma_crt_all_four comma_crt_shifted_masks_def comma_crt_shifted_axis_def}
              in resolve_tac context [rule OF prems] 1 THEN
                SOLVED' (simp_tac solve) 1 THEN SOLVED' (K (auto_tac solve)) 1
              end)
          fun pull {proof,issued,reused} =
            let
              val at_target = Drule.infer_instantiate ctxt
                [(("crt_clock",0),Thm.cterm_of ctxt shift)] proof
            in (at_target OF [inside],issued,reused) end
          val north = pull (receiver north_root north_label shifted)
          val zero = pull (receiver zero_root zero_label shifted)
        in {north=north,zero=zero} end
    in certify end
end
