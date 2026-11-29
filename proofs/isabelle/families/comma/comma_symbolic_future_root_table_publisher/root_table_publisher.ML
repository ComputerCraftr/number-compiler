(* Assemble already authenticated literal root rows. This module neither
   computes source masks nor asserts physical stop or graph authority. *)
structure Comma_M204_Root_Table_Publisher =
struct
  type receipt = {node_id: int, rows: term, exact: thm}
  val root_ids = [4815,4915,5012,5102,5197,5273,5357,5457,
                  5554,5646,5738,5825,5925,6001,6101,6201]
  val natT = @{typ nat}
  val rowT = HOLogic.mk_prodT (natT,natT)
  val familyT = HOLogic.mk_prodT (natT,HOLogic.listT rowT)
  fun nat n = HOLogic.mk_number natT n
  fun number label value =
    (case try HOLogic.dest_number value of
      SOME (typ,n) => if typ = natT andalso n >= 0 then n else error (label ^ " is not a natural numeral")
    | NONE => error (label ^ " is not a literal natural"))
  fun strictly_sorted xs = (case xs of [] => true | [_] => true
    | a::b::rest => a < b andalso strictly_sorted (b::rest))
  fun target node_id rows =
    let
      val cid = Bound 1
      val phase = Bound 0
      val eval = @{term "comma_crt_mdd_eval_phase :: nat list \<Rightarrow> nat comma_crt_mdd_node list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option"} $
        @{term "[3,4,7,11] :: nat list"} $ @{term comma_m204_candidate_nodes}
      val member = @{term comma_phase_member} $
        (@{term comma_mdd_sparse_mask_lookup} $ rows $ cid) $ phase
      val guard = @{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"} $ phase $ nat 924
      val answer = HOLogic.mk_eq (eval $ phase $ nat node_id,
        @{term "Some :: nat \<Rightarrow> nat option"} $ cid)
    in HOLogic.mk_Trueprop (HOLogic.mk_all ("cid",natT,
      HOLogic.mk_all ("phase",natT,HOLogic.mk_eq (member,HOLogic.mk_conj (guard,answer))))) end
  fun validate (expected, {node_id,rows,exact}: receipt) =
    let
      val _ = if node_id = expected then () else
        error ("root receipt is out of canonical order: expected " ^ Int.toString expected ^
          ", received " ^ Int.toString node_id)
      val _ = if fastype_of rows = HOLogic.listT rowT andalso null (Term.add_frees rows [])
        andalso null (Term.add_vars rows []) then () else error "root receipt rows are open or ill-typed"
      val values = (HOLogic.dest_list rows handle TERM _ => error "root receipt rows are not a literal list")
      fun row entry =
        let val (cid,bits) = (HOLogic.dest_prod entry handle TERM _ => error "root row is not a literal pair")
            val id = number "root class" cid
            val _ = if id < 4716 then () else error "root class is outside the M204 class universe"
            val _ = number "root phase mask" bits
        in id end
      val ids = map row values
      val _ = if strictly_sorted ids then () else error "root receipt labels are not strictly sorted"
      val _ = if Thm.prop_of exact aconv target node_id rows then () else
        error ("root receipt theorem has the wrong all-class/all-phase target for node " ^ Int.toString node_id)
      val _ = if null (Thm.hyps_of exact) andalso Thm.nprems_of exact = 0 andalso
        null (Thm.tpairs_of exact) andalso null (Thm_Deps.all_oracles [exact]) andalso
        not (Thm_Deps.has_skip_proof [exact]) then () else error "root receipt is conditional or not kernel-clean"
    in (node_id,rows,exact) end
  fun prepare ctxt receipts =
    let
      val _ = if length receipts = 16 then () else error "root table publisher requires exactly 16 receipts"
      val checked = map validate (root_ids ~~ receipts)
      val predicate = @{term comma_m204_root_row_checked}
      val context = Comma_Entry_Arithmetic.natural_context ctxt |>
        Simplifier.add_simps @{thms sorted_wrt.simps list.map list.set ball_simps list.size}
      fun prove_row (node_id,rows,exact) =
        let
          val sorted_prop = HOLogic.mk_Trueprop (@{term "sorted_wrt ((<) :: nat \<Rightarrow> nat \<Rightarrow> bool)"} $
            (@{term "map :: (nat \<times> nat \<Rightarrow> nat) \<Rightarrow> (nat \<times> nat) list \<Rightarrow> nat list"} $
              @{term "fst :: nat \<times> nat \<Rightarrow> nat"} $ rows))
          val sorted = Goal.prove ctxt [] [] sorted_prop (fn _ => simp_tac context 1)
          val row_rule = Drule.infer_instantiate ctxt
            [(("node_id",0),Thm.cterm_of ctxt (nat node_id)), (("rows",0),Thm.cterm_of ctxt rows)]
            @{thm comma_m204_root_row_checkedI}
          val row_fact = row_rule OF [sorted,exact]
        in (HOLogic.mk_prod (nat node_id,rows),row_fact) end
      val built = map prove_row checked
      val entries = map fst built
      val table = HOLogic.mk_list familyT entries
      val all_rows = Comma_CRT_MDD_Proof_Utils.literal_list_all ctxt "root receipt rows"
        predicate entries (map snd built)
      val size_prop = HOLogic.mk_Trueprop (HOLogic.mk_eq
        (@{term "length :: comma_m204_root_table \<Rightarrow> nat"} $ table,nat 16))
      val size = Goal.prove ctxt [] [] size_prop (fn _ => simp_tac context 1)
      val roots_prop = HOLogic.mk_Trueprop (HOLogic.mk_eq
        (@{term "map :: (nat \<times> (nat \<times> nat) list \<Rightarrow> nat) \<Rightarrow> comma_m204_root_table \<Rightarrow> nat list"} $
          @{term "fst :: nat \<times> (nat \<times> nat) list \<Rightarrow> nat"} $ table,
         @{term comma_m204_candidate_roots}))
      val roots = Goal.prove ctxt [] [] roots_prop (fn _ =>
        simp_tac (context |> Simplifier.add_simp @{thm comma_m204_candidate_roots_def}) 1)
      val result = @{thm comma_m204_root_table_checkedI} OF [size,roots,all_rows]
      val expected = HOLogic.mk_Trueprop (@{term comma_m204_root_table_checked} $ table)
      val _ = if Thm.prop_of result aconv expected andalso null (Thm.hyps_of result) andalso
        Thm.nprems_of result = 0 andalso null (Thm.tpairs_of result) andalso
        null (Thm_Deps.all_oracles [result]) andalso not (Thm_Deps.has_skip_proof [result])
        then () else error "assembled root table failed its exact kernel target"
    in {table=table, checked=result} end
  fun publish name receipts lthy =
    let
      val {table,checked} = prepare (Local_Theory.target_of lthy) receipts
      val ((_,(_,definition)), lthy1) = Local_Theory.define
        ((Binding.name name, NoSyn), ((Binding.name (name ^ "_def"), []),table)) lthy
      val ctxt1 = Local_Theory.target_of lthy1
      val converted = Conv.fconv_rule
        (Simplifier.rewrite (put_simpset HOL_basic_ss ctxt1 |>
          Simplifier.add_simp (Thm.symmetric definition))) checked
      val (_, lthy2) = Local_Theory.note
        ((Binding.name (name ^ "_checked"), []),[converted]) lthy1
      val class_bit = @{thm comma_m204_root_table_class_bit} OF [converted]
      val (_, lthy3) = Local_Theory.note
        ((Binding.name (name ^ "_class_bit"), []),[class_bit]) lthy2
      val (_, lthy4) = Local_Theory.note
        ((Binding.name (name ^ "_literal_rows"), []),[definition]) lthy3
    in lthy4 end
end
