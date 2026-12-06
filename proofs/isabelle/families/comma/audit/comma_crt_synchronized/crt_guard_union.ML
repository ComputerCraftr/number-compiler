(* Certify containment in a union of whole rectangles. An overlapping
   cover can split one port, but does not authorize cross-box combinations. *)
structure Comma_CRT_Guard_Union =
struct
  structure Cofactor = Comma_CRT_Guarded_Cofactor
  structure Read = Comma_CRT_Summary_Compare

  fun region rectangles =
    @{term "\<lambda>options :: nat set list list.
      \<Union>m\<in>set options. comma_crt_box m"} $
      HOLogic.mk_list @{typ "nat set list"} (map Cofactor.guard rectangles)
      |> Envir.beta_norm

  fun cover_counted reserve ctxt masks rectangles =
    let
      val _ = Cofactor.guard masks
      val _ = if null rectangles then error "CRT guard union has no receiving region" else ()
      val clock = Read.clock
      val target = region rectangles
      val property = lambda clock (HOLogic.mk_mem (clock,target))
      fun subset inside outside = forall (op =) (map2 Read.overlap inside outside ~~ inside)

      fun single selected =
        let
          val bound = Drule.infer_instantiate ctxt
            [(("a",0),Thm.cterm_of ctxt (Cofactor.guard selected))] @{thm UN_I}
        in Read.prove_here ctxt selected property (fn {context,prems} =>
          let
            val scalar = put_simpset HOL_basic_ss context |> Simplifier.add_simps
              @{thms list.set insert_iff empty_iff simp_thms}
          in
            resolve_tac context [bound] 1 THEN
            SOLVED' (simp_tac scalar) 1 THEN
            resolve_tac context prems 1
          end)
        end

      fun split box selected =
        let val shared = map2 Read.overlap box selected
        in if member (op =) shared 0 then NONE
          else get_first (fn (i,part) => if part = nth box i then NONE
            else SOME (i,part)) (map_index I shared)
        end

      fun check box =
        let
          val _ = reserve ()
        in
          (case find_first (subset box) rectangles of
            SOME selected => Cofactor.weaken ctxt box selected property (single selected)
          | NONE =>
              let
                val (axis,inside) = (case get_first (split box) rectangles of
                  SOME part => part | NONE => error "CRT guard union has an uncovered portion")
                val outside = nth box axis - inside
                fun checked mask = (mask,check (Read.select box axis mask))
              in Cofactor.join ctxt box axis [checked inside,checked outside] property end)
        end
    in check masks end

  fun cover_receiving_counted reserve ctxt masks rectangles =
    let
      val rotated = map2 Cofactor.advance_mask Comma_CRT_Proposals.domains masks
      val clock = Read.clock
      val receiving = @{term comma_summary_clock_next} $ clock
      fun bind inputs rule = Drule.infer_instantiate ctxt
        (map (fn (key,t) => ((key,0),Thm.cterm_of ctxt t)) inputs) rule
      val cover_at_receiver = bind [("crt_clock",receiving)] (cover_counted reserve ctxt rotated rectangles)
      val transport = bind [("c",clock),("here",Cofactor.guard masks),
        ("receiving",Cofactor.guard rotated)] @{thm comma_crt_next_box}
      val property = lambda clock (HOLogic.dest_Trueprop (Thm.concl_of cover_at_receiver))
    in Read.prove_here ctxt masks property (fn {context,prems} =>
      let
        val scalar = context |> Simplifier.add_simps
          @{thms comma_crt_all_four list.set nth_Cons' fst_conv snd_conv}
      in
        resolve_tac context [cover_at_receiver] 1 THEN
        resolve_tac context [transport] 1 THEN
        resolve_tac context prems 1 THEN simp_tac scalar 1 THEN auto_tac scalar
      end)
    end
  fun budget limit =
    let val remaining = Unsynchronized.ref limit
    in fn () => if !remaining > 0 then remaining := !remaining-1
      else error "CRT guard union exceeds its checked-work budget" end

  fun cover ctxt limit = cover_counted (budget limit) ctxt
  fun cover_receiving ctxt limit = cover_receiving_counted (budget limit) ctxt

end
