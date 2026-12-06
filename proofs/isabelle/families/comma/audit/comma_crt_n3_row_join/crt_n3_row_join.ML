(* Compose the existing physical and class certificates at the two checked
   clocks. Numeric labels identify rows only after both sides have proofs. *)
structure Comma_CRT_N3_Row_Join =
struct
  val nat = HOLogic.mk_number @{typ nat}
  fun equality fact = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of fact))
  fun reader fact = fst (Term.dest_comb (fst (equality fact)))
  fun selected fact =
    (case Term.strip_comb (snd (equality fact)) of
      (Const (name,_),[value]) =>
        if name = @{const_name Some} andalso fastype_of value = @{typ nat} then value
        else error "N3 class selector lacks an exact natural result"
    | _ => error "N3 class selector returned no checked class")
  fun row_term fact =
    let val (lhs,_) = equality fact
      val (head,args) = Term.strip_comb lhs
      val _ = if head = @{term "comma_future_labeled_output_lookup ::
        nat comma_future_labeled_class_row list \<Rightarrow> nat \<Rightarrow>
          (nat \<times> comma_decade_terminal) option"} andalso length args = 2
        then () else error "N3 class output fact has wrong shape"
    in hd args end

  fun define_class_reader name digit (parent,north,zero) lthy =
    let
      val body = @{term "(\<lambda>fork parent north zero kind digit clock.
        if kind = Comma_N \<and> digit = 3 then parent clock
        else if kind = Comma_N \<and> digit = fork then north clock
        else if kind = Comma_Z \<and> digit = fork then zero clock else None) ::
          nat \<Rightarrow> (comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
          (comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
          (comma_summary_clock \<Rightarrow> nat option) \<Rightarrow>
          comma_boundary_kind \<Rightarrow> nat \<Rightarrow> comma_summary_clock \<Rightarrow> nat option"}
        $ nat digit $ parent $ north $ zero |> Envir.beta_norm
      val ((local_reader,(_,local_definition)),updated) = Local_Theory.define
        ((Binding.name name,NoSyn),((Binding.empty,[]),body)) lthy
      val target = Local_Theory.target_morphism updated
    in (Morphism.term target local_reader,Morphism.thm target local_definition,updated) end

  fun issue lthy =
    let
      val ctxt = Local_Theory.target_of lthy
      val physical = @{thms comma_crt_n3_exact_readers}
      val row39 = @{thms comma_future_dead_scoped_39}
      val row8 = @{thms comma_future_dead_scoped_8}
      val _ = if length physical = 8 andalso length row39 = 3 andalso length row8 = 3
        then () else error "N3 row join requires the complete ordered receipts"
      val p3 = reader (nth physical 1)
      val p5 = reader (nth physical 2)
      val z5 = reader (nth physical 3)
      val _ = if p3 aconv reader (nth physical 5) andalso
          p5 aconv reader (nth physical 6) andalso z5 aconv reader (nth physical 7)
        then () else error "N3 phases use different selector readers"
      val source = @{term "comma_crt_checked_head_controls"}
      val (class_reader,reader_def,updated) =
        define_class_reader "comma_crt_n3_bounded_class_reader" 5 (p3,p5,z5) lthy
      val context = Local_Theory.target_of updated
      val rows = row_term (hd row39)
      val _ = if rows aconv row_term (hd row8) then ()
        else error "N3 phase receipts do not share the same class rows"
      val summary = Free ("summary", @{typ "comma_summary_clock \<Rightarrow> nat \<Rightarrow>
        nat \<times> comma_decade_terminal"})
      val north = @{term Comma_N}
      val zero = @{term Comma_Z}
      val shallow = put_simpset HOL_basic_ss context |> Simplifier.add_simps
        @{thms if_True if_False numeral_eq_iff numeral_neq_zero zero_neq_numeral
          num.simps simp_thms comma_boundary_kind.distinct prod.inject}
      fun exact context wanted facts =
        Goal.prove context [] [] (HOLogic.mk_Trueprop wanted)
          (fn _ => SOLVED' (simp_tac (context |> Simplifier.add_simps facts)) 1)
      fun phase (p,base,row) =
        let
          val clock = @{term comma_summary_clock_of} $ nat p
          fun read kind digit = class_reader $ kind $ nat digit $ clock
          val checked_chart = nth physical base
          val parent_read = nth physical (base+1)
          val north_read = nth physical (base+2)
          val zero_read = nth physical (base+3)
          val (cid,n,z) = (selected parent_read,selected north_read,selected zero_read)
          val q = HOLogic.mk_prod (north,HOLogic.mk_prod (nat 3,nat p))
          val valid = exact (context |> Simplifier.add_simp @{thm comma_boundary_valid_def})
            (@{term comma_boundary_valid} $ q) []
          val projection = Drule.infer_instantiate context
            [(("summary",0),Thm.cterm_of context summary),(("q",0),Thm.cterm_of context q)]
            @{thm comma_crt_source_head_projection} OF [valid]
          fun prove_read kind digit fact =
            exact shallow (HOLogic.mk_eq (read kind digit,snd (equality fact))) [reader_def,fact]
          val ports = @{thm comma_crt_n3_checked_slots} OF [nth row 1]
          val arguments = [("rows",rows),("class_reader",class_reader),("controls",source),
            ("summary",summary),("p",nat p),("cid",cid),("n",n),("z",z)]
          val rule = Drule.infer_instantiate context
            (map (fn (id,value) => ((id,0),Thm.cterm_of context value)) arguments)
            @{thm comma_crt_n3_row_from_checked_ports}
          val exact_source = rule OF [projection,checked_chart,prove_read north 3 parent_read,
            prove_read north 5 north_read,prove_read zero 5 zero_read,hd row,ports]
        in Goal.prove context ["summary"] [] (Thm.concl_of exact_source)
          (fn {context,...} => SOLVED' (resolve_tac context [exact_source]) 1) end
      val proofs = [phase (10,0,row39), phase (25,4,row8)]
      val _ = Comma_Proof_Dependency_Audit.require_native_clean context
        "N3 checked physical class rows" proofs
      val _ = if null (Thm_Deps.all_oracles proofs) andalso not (Thm_Deps.has_skip_proof proofs)
        then () else error "N3 row join has an oracle or skipped proof"
    in #2 (Local_Theory.note ((Binding.name "comma_crt_n3_checked_class_rows",[]),proofs) updated) end
end
