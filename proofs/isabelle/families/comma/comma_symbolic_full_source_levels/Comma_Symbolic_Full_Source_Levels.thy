theory Comma_Symbolic_Full_Source_Levels
  imports Comma_Symbolic_B32_Dyadic.Comma_Symbolic_B32_Dyadic
begin

text \<open>Full typed source rows retain completed terminals. These rules do
not change the independently checked bad-support closure.\<close>

lemma comma_full_atom_from_raw:
  assumes binding: "comma_semantic_phase_program_for_class cid = Some program"
    and raw: "comma_guarded_round_rows program 0 (mask 924) = rows"
  shows "comma_guarded_decade_atom cid =
    map (\<lambda>(guard,out). (guard,comma_guard_round_result out)) rows"
  using assms by (simp add: comma_guarded_decade_atom_def)

lemma comma_full_seed_equiv:
  assumes size: "length seeds = 46"
    and checked: "\<And>cid. cid < 46 \<Longrightarrow>
      comma_guarded_phase_equiv (seeds!cid) (comma_guarded_decade_atom cid)"
  shows "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_source_levels 0)"
  using size checked unfolding comma_guarded_source_levels.simps
  by (auto simp: list_all2_conv_all_nth nth_map nth_upt)

lemma comma_full_levels_equiv:
  assumes seed: "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_source_levels 0)"
  shows "list_all2 comma_guarded_phase_equiv (comma_sparse_levels k seeds) (comma_guarded_source_levels k)"
proof (induction k)
  case 0
  then show ?case using seed
    by (auto simp: list_all2_conv_all_nth nth_map
      intro: comma_sparse_equiv_trans[OF comma_sparse_compact_equiv])
next
  case (Suc k)
  then show ?case using comma_sparse_square_equiv[OF Suc.IH, of "2^k"]
    by (simp add: comma_sparse_receive_def[abs_def] Let_def)
qed

theorem comma_full_levels_select:
  assumes seed: "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_source_levels 0)"
    and cid: "cid < 46" and phase: "phase < 924"
  shows "(\<exists>g. (g,out) \<in> set (comma_sparse_levels k seeds ! cid) \<and> bit g phase) =
    (out = comma_guarded_source_action k cid phase)"
proof -
  have levels: "list_all2 comma_guarded_phase_equiv (comma_sparse_levels k seeds) (comma_guarded_source_levels k)"
    by (rule comma_full_levels_equiv[OF seed])
  have length: "length (comma_sparse_levels k seeds) = 46"
    using levels by (simp add: list_all2_lengthD comma_guarded_source_level_size)
  have selected: "comma_guarded_phase_equiv (comma_sparse_levels k seeds ! cid)
      (comma_guarded_source_levels k ! cid)"
    by (rule list_all2_nthD[OF levels]) (simp add: cid length)
  have exact: "comma_guarded_rows_exact (comma_guarded_source_levels k ! cid) (comma_guarded_source_action k cid)"
    by (rule comma_guarded_source_levels_exact[OF cid])
  have selected_point: "(\<exists>g. (g,out) \<in> set (comma_sparse_levels k seeds ! cid) \<and> bit g phase) =
      (\<exists>g. (g,out) \<in> set (comma_guarded_source_levels k ! cid) \<and> bit g phase)"
    using selected phase by (auto simp: comma_guarded_phase_equiv_def)
  have exact_point: "(\<exists>g. (g,out) \<in> set (comma_guarded_source_levels k ! cid) \<and> bit g phase) =
      (out = comma_guarded_source_action k cid phase)"
    using exact phase by (auto simp: comma_guarded_rows_exact_def)
  show ?thesis using selected_point exact_point by simp
qed

ML \<open>
  val checked = @{thms comma_full_atom_from_raw comma_full_seed_equiv
    comma_full_levels_equiv comma_full_levels_select};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Full typed source levels"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "full source levels use oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "full source levels skip proof" else ();
\<close>
ML \<open>
  val ctxt = @{context};
  val full = Comma_Sparse_Levels.make_full ctxt "Comma_Symbolic_Full_Source_Levels";
  val bad_only = Comma_Sparse_Levels.make ctxt "Comma_Symbolic_Full_Source_Levels";
  val empty = @{term "[]::comma_guarded_row"};
  val first = @{term "[(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2)),(2,Comma_Guarded_Live 1)]::comma_guarded_row"};
  val second = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val seeds = HOLogic.mk_list @{typ comma_guarded_row} (first :: second :: replicate 44 empty);
  val _ = (case Exn.capture (#compile bad_only) seeds of
      Exn.Exn (ERROR "Sparse source row is not fully reduced") => ()
    | Exn.Exn exn => Exn.reraise exn
    | Exn.Res _ => error "bad-only compiler accepted Stop");
  val levels = #compile full seeds;
  val first_join = hd (HOLogic.dest_list (Thm.term_of (Thm.rhs_of (nth levels 1))));
  val base_rows = Thm.term_of (Thm.rhs_of (hd levels));
  val base_first = hd (HOLogic.dest_list base_rows);
  val single = #compact_join full 1 base_first base_rows;
  val _ = if Thm.term_of (Thm.rhs_of single) aconv first_join then ()
    else error "Single source join differs from the whole dyadic level";
  val cells = HOLogic.dest_list first_join;
  val preserved = @{term "(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2))::nat \<times> comma_guarded_decade"};
  val lifted = @{term "(2,Comma_Guarded_Stop 1 Comma_Terminal_Landmine)::nat \<times> comma_guarded_decade"};
  val _ = if exists (fn cell => cell aconv preserved) cells andalso
      exists (fn cell => cell aconv lifted) cells then ()
    else error ("full source join changed first-stop semantics: " ^ Syntax.string_of_term ctxt first_join);
  val _ = if null (Thm_Deps.all_oracles (single :: levels)) then () else error "full source fixture uses oracle";
  val _ = if Thm_Deps.has_skip_proof (single :: levels) then error "full source fixture skips proof" else ();
\<close>
end
