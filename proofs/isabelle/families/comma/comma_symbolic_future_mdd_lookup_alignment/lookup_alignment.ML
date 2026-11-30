(* A kernel equality for a sorted sequence of sparse lookups. *)
structure Comma_MDD_Lookup_Alignment =
struct
  fun sorted ctxt labels =
    let
      val sorted_prop = HOLogic.mk_Trueprop
        (@{term "sorted_wrt ((<) :: nat \<Rightarrow> nat \<Rightarrow> bool)"} $ labels)
      val context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms sorted_wrt.simps list.set ball_simps}
    in Goal.prove ctxt [] [] sorted_prop (fn _ => simp_tac context 1) end

  fun issue_sorted ctxt sorted rows labels =
    let
      val expected_sorted = HOLogic.mk_Trueprop
        (@{term "sorted_wrt ((<) :: nat \<Rightarrow> nat \<Rightarrow> bool)"} $ labels)
      val sorted = Comma_CRT_MDD_Proof_Utils.exact_prop ctxt "MDD alignment sorted labels"
        expected_sorted sorted
      val context = Comma_Entry_Arithmetic.natural_context ctxt |> Simplifier.add_simps
        @{thms list.map list.size Let_def
          comma_mdd_lookup_advance.simps comma_mdd_lookup_align.simps
          comma_mdd_sparse_mask_lookup.simps}
      val law = Drule.infer_instantiate ctxt
        [(("rows",0),Thm.cterm_of ctxt rows),(("labels",0),Thm.cterm_of ctxt labels)]
        @{thm comma_mdd_lookup_align_exact} OF [sorted]
      val alignment = law RS @{thm eq_reflection}
      val reduced = Simplifier.rewrite context (Thm.lhs_of alignment)
      val result = Thm.transitive (Thm.symmetric alignment) reduced
      val expected = @{term "map :: (nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat list"} $
        (@{term comma_mdd_sparse_mask_lookup} $ rows) $ labels
      val _ = if Thm.term_of (Thm.lhs_of result) aconv expected then ()
        else error "MDD alignment changed the exact lookup request"
      val _ = ignore (HOLogic.dest_list (Thm.term_of (Thm.rhs_of result)))
    in result end

  fun issue ctxt rows labels = issue_sorted ctxt (sorted ctxt labels) rows labels

  (* Project one checked head and one checked tail at each step; no indexed
     traversal of the vector or unchecked host-computed lookup is used. *)
  fun project ctxt rows labels vector =
    let
      val expected = @{term "map :: (nat \<Rightarrow> nat) \<Rightarrow> nat list \<Rightarrow> nat list"} $
        (@{term comma_mdd_sparse_mask_lookup} $ rows) $ labels
      val _ = if Thm.term_of (Thm.lhs_of vector) aconv expected andalso
          null (Thm.hyps_of vector) andalso Thm.nprems_of vector = 0 andalso
          null (Thm.tpairs_of vector) then () else error "MDD alignment vector changed request"
      val items = HOLogic.dest_list labels
      val values = HOLogic.dest_list (Thm.term_of (Thm.rhs_of vector))
      val _ = if length items = length values then () else error "MDD alignment vector length mismatch"
      val hd_ct = Thm.cterm_of ctxt @{term "hd :: nat list \<Rightarrow> nat"}
      val tl_ct = Thm.cterm_of ctxt @{term "tl :: nat list \<Rightarrow> nat list"}
      val project_context = put_simpset HOL_basic_ss ctxt |> Simplifier.add_simps @{thms list.sel}
      fun loop [] [] _ = []
        | loop (cid::rest) (bits::more) current =
            let
              val map_step = Conv.rewr_conv (@{thm list.map(2)} RS @{thm eq_reflection})
                (Thm.lhs_of current)
              val exposed = Thm.transitive (Thm.symmetric map_step) current
              fun select selector = Conv.fconv_rule (Simplifier.rewrite project_context)
                (Thm.combination (Thm.reflexive selector) exposed)
              val head = select hd_ct
              val tail = select tl_ct
              val target = @{term comma_mdd_sparse_mask_lookup} $ rows $ cid
              val _ = if Thm.term_of (Thm.lhs_of head) aconv target andalso
                  Thm.term_of (Thm.rhs_of head) aconv bits then ()
                else error "MDD aligned head changed the exact lookup"
            in head :: loop rest more tail end
        | loop _ _ _ = error "MDD alignment projection length mismatch"
    in loop items values vector end
end
