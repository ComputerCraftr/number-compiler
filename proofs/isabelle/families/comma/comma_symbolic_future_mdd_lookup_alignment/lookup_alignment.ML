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
      val scalar = Comma_Entry_Arithmetic.natural_context ctxt
      val law = Drule.infer_instantiate ctxt
        [(("rows",0),Thm.cterm_of ctxt rows),(("labels",0),Thm.cterm_of ctxt labels)]
        @{thm comma_mdd_lookup_align_exact} OF [sorted]
      val alignment = law RS @{thm eq_reflection}
      val advance_head = @{term comma_mdd_lookup_advance}
      fun reduce_if ct =
        let
          val condition = Conv.fun_conv (Conv.fun_conv (Conv.arg_conv (Simplifier.rewrite scalar))) ct
          val selected = Conv.first_conv
            [Conv.rewr_conv (@{thm if_True} RS @{thm eq_reflection}),
             Conv.rewr_conv (@{thm if_False} RS @{thm eq_reflection})] (Thm.rhs_of condition)
        in Thm.transitive condition selected end
      fun advance input =
        let
          val (_,args) = strip_comb (Thm.term_of input)
          val row_term = (case args of [r,_] => r | _ => error "MDD advance request shape")
          val empty = (case row_term of Const (name,_) => name = @{const_name Nil} | _ => false)
          val equation = Conv.rewr_conv
            ((if empty then @{thm comma_mdd_lookup_advance.simps(1)}
              else @{thm comma_mdd_lookup_advance.simps(2)}) RS @{thm eq_reflection}) input
        in
          if empty then equation else
            let
              val choice = reduce_if (Thm.rhs_of equation)
              val step = Thm.transitive equation choice
              val (head,_) = strip_comb (Thm.term_of (Thm.rhs_of step))
            in if head aconv advance_head then Thm.transitive step (advance (Thm.rhs_of step))
               else step end
        end
      fun lookup input =
        let
          val (_,args) = strip_comb (Thm.term_of input)
          val row = (case args of [r,_] => r | _ => error "MDD lookup request shape")
          val empty = (case row of Const (name,_) => name = @{const_name Nil} | _ => false)
          val equation = Conv.rewr_conv
            ((if empty then @{thm comma_mdd_sparse_mask_lookup.simps(1)}
              else @{thm comma_mdd_sparse_mask_lookup.simps(2)}) RS @{thm eq_reflection}) input
          val first = if empty then equation else Thm.transitive equation (reduce_if (Thm.rhs_of equation))
          val (head,_) = strip_comb (Thm.term_of (Thm.rhs_of first))
          val result = if head aconv @{term "If :: bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat"}
            then Thm.transitive first (reduce_if (Thm.rhs_of first)) else first
          val _ = ignore (HOLogic.dest_number (Thm.term_of (Thm.rhs_of result)))
        in result end
      fun cursor input =
        let
          val (with_rows,label_ct) = Thm.dest_comb input
          val (_,rows_ct) = Thm.dest_comb with_rows
          val empty = (case Thm.term_of label_ct of Const (name,_) => name = @{const_name Nil} | _ => false)
        in
          if empty then
            Conv.rewr_conv (@{thm comma_mdd_lookup_align.simps(1)} RS @{thm eq_reflection}) input
          else
            let
              val (with_head,tail_ct) = Thm.dest_comb label_ct
              val (_,cid_ct) = Thm.dest_comb with_head
              val advance_ct = Thm.apply (Thm.apply (Thm.cterm_of ctxt advance_head) rows_ct) cid_ct
              val advance_eq = advance advance_ct
              val suffix_ct = Thm.rhs_of advance_eq
              val rule = Drule.infer_instantiate ctxt
                [(("rows",0),rows_ct),(("cid",0),cid_ct),(("labels",0),tail_ct),
                 (("suffix",0),suffix_ct)] @{thm comma_mdd_lookup_align_cursor}
              val step = (rule OF [advance_eq RS @{thm meta_eq_to_obj_eq}]) RS @{thm eq_reflection}
              val _ = if Thm.term_of (Thm.lhs_of step) aconv Thm.term_of input then ()
                else error "MDD cursor changed its exact alignment request"
              val (cons_head,tail_input) = Thm.dest_comb (Thm.rhs_of step)
              val (cons_ct,head_input) = Thm.dest_comb cons_head
              val head_eq = lookup head_input
              val tail_eq = cursor tail_input
              val combined = Thm.combination (Thm.combination (Thm.reflexive cons_ct) head_eq) tail_eq
            in Thm.transitive step combined end
        end
      val reduced = cursor (Thm.lhs_of alignment)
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
