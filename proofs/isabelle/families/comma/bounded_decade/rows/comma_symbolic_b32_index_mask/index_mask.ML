(* A proof-producing numeric index coverage ledger. Inputs are transient list
   positions, never source semantics, ranks, or runtime artifact keys. *)
structure Comma_Source_Index_Mask =
struct
  fun make ctxt =
    let
      val masks = Comma_Sector_Guards.make ctxt {max_nodes=8192}
      val natT = @{typ nat}
      val arithmetic = Comma_Entry_Arithmetic.natural_context ctxt
      val numeric = arithmetic |> Simplifier.add_simps
        @{thms Let_def id_apply power_numeral_even power_numeral_odd power_0 power_one_right power_Suc0_right
          mask_eq_exp_minus_1 push_bit_numeral push_bit_Suc_numeral push_bit_0_id
          push_bit_of_0 push_bit_of_1 comma_guard_push_one_numeral}
      fun certify indices bound =
        let
          val values = HOLogic.dest_list indices
          fun build [] =
                let val zero = @{thm comma_source_index_mask.simps(1)} RS @{thm eq_reflection}
                in (HOLogic.mk_number natT 0,zero) end
            | build (index::rest) =
                let
                  val (tail,tail_eq) = build rest
                  val rule = Drule.infer_instantiate ctxt
                    [(("index",0),Thm.cterm_of ctxt index),
                     (("indices",0),Thm.cterm_of ctxt (HOLogic.mk_list natT rest))]
                    @{thm comma_source_index_mask.simps(2)} RS @{thm eq_reflection}
                  val set_head = @{term "set_bit :: nat \<Rightarrow> nat \<Rightarrow> nat"}
                  val lifted = Thm.combination
                    (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt set_head))
                      (Thm.reflexive (Thm.cterm_of ctxt index))) tail_eq
                  val set_request = set_head $ index $ tail
                  val unpack = Conv.rewr_conv (@{thm set_bit_eq_or} RS @{thm eq_reflection})
                    (Thm.cterm_of ctxt set_request)
                  val push_request = @{term "push_bit :: nat \<Rightarrow> nat \<Rightarrow> nat"} $ index $
                    HOLogic.mk_number natT 1
                  val push_eq = Simplifier.rewrite numeric (Thm.cterm_of ctxt push_request)
                  val or_head = Term.head_of @{term "a OR b :: nat"}
                  val or_lift = Thm.combination
                    (Thm.combination (Thm.reflexive (Thm.cterm_of ctxt or_head))
                      (Thm.reflexive (Thm.cterm_of ctxt tail))) push_eq
                  val bit = Thm.term_of (Thm.rhs_of push_eq)
                  val _ = if can HOLogic.dest_number bit then () else
                    error ("source index singleton did not reduce: " ^ Syntax.string_of_term ctxt bit)
                  val union = #theorem (#mask_or masks tail bit)
                  val eq = Thm.transitive rule (Thm.transitive lifted
                    (Thm.transitive unpack (Thm.transitive or_lift union)))
                in (Thm.term_of (Thm.rhs_of union),eq) end
          val (_,computed) = build values
          val mask_request = @{term "mask :: nat \<Rightarrow> nat"} $ bound
          val mask_eq = Simplifier.rewrite numeric (Thm.cterm_of ctxt mask_request)
          val _ = if Thm.term_of (Thm.rhs_of computed) aconv Thm.term_of (Thm.rhs_of mask_eq)
            then () else error "index mask does not cover the requested range"
          val equality = Thm.transitive computed (Thm.symmetric mask_eq) RS @{thm meta_eq_to_obj_eq}
          val theorem = @{thm comma_source_index_cover_from_mask} OF [equality]
          val _ = if null (Thm.hyps_of theorem) andalso Thm.nprems_of theorem = 0 andalso
              null (Thm.tpairs_of theorem) then () else error "index mask coverage is conditional"
        in theorem end
    in {certify=certify} end
end
