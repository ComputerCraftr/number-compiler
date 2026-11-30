theory Comma_Symbolic_B32_Dyadic
  imports Comma_Symbolic_B32_Sparse_Join.Comma_Symbolic_B32_Sparse_Join
    Comma_Symbolic_B32_Clock.Comma_Symbolic_B32_Clock
begin

unbundle bit_operations_syntax

type_synonym comma_guarded_row = "(nat \<times> comma_guarded_decade) list"

fun comma_sparse_insert :: "nat \<times> comma_guarded_decade \<Rightarrow> comma_guarded_row \<Rightarrow> comma_guarded_row" where
  "comma_sparse_insert cell [] = [cell]"
| "comma_sparse_insert (bits,out) ((guard,result)#rest) =
    (if out=result then (bits OR guard,result)#rest
     else (guard,result)#comma_sparse_insert (bits,out) rest)"

definition comma_sparse_compact :: "comma_guarded_row \<Rightarrow> comma_guarded_row" where
  "comma_sparse_compact rows = foldr comma_sparse_insert rows []"

definition comma_sparse_receive :: "comma_guarded_row list \<Rightarrow> nat \<Rightarrow> comma_guarded_row" where
  "comma_sparse_receive rows child =
    (if child<length rows then rows!child else comma_guarded_invalid_rows)"

definition comma_sparse_square :: "nat \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list" where
  "comma_sparse_square n rows =
    map (\<lambda>left. comma_sparse_compact (comma_guarded_decade_join n left (comma_sparse_receive rows))) rows"

fun comma_sparse_levels :: "nat \<Rightarrow> comma_guarded_row list \<Rightarrow> comma_guarded_row list" where
  "comma_sparse_levels 0 rows = map comma_sparse_compact rows"
| "comma_sparse_levels (Suc k) rows = comma_sparse_square (2^k) (comma_sparse_levels k rows)"

lemma comma_sparse_equiv_refl: "comma_guarded_phase_equiv row row"
  by (simp add: comma_guarded_phase_equiv_def)

lemma comma_sparse_equiv_trans:
  "comma_guarded_phase_equiv a b \<Longrightarrow> comma_guarded_phase_equiv b c \<Longrightarrow>
    comma_guarded_phase_equiv a c"
  by (auto simp: comma_guarded_phase_equiv_def)

lemma comma_sparse_equiv_cons:
  assumes eq: "comma_guarded_phase_equiv left right"
  shows "comma_guarded_phase_equiv (cell#left) (cell#right)"
proof (unfold comma_guarded_phase_equiv_def, intro allI impI)
  fix phase :: nat and out :: comma_guarded_decade
  assume phase: "phase<924"
  have selected: "(\<exists>g. (g,out) \<in> set left \<and> bit g phase) =
      (\<exists>g. (g,out) \<in> set right \<and> bit g phase)"
    using eq phase by (auto simp: comma_guarded_phase_equiv_def)
  show "(\<exists>g. (g,out) \<in> set (cell#left) \<and> bit g phase) =
      (\<exists>g. (g,out) \<in> set (cell#right) \<and> bit g phase)"
    using selected by (simp only: set_simps) blast
qed

lemma comma_sparse_insert_equiv:
  "comma_guarded_phase_equiv (comma_sparse_insert cell rows) (cell#rows)"
proof (induction rows)
  case Nil
  then show ?case by (simp add: comma_sparse_equiv_refl)
next
  case (Cons row rest)
  obtain bits out where cell: "cell = (bits,out)" by (cases cell)
  obtain guard result where row: "row = (guard,result)" by (cases row)
  show ?case
  proof (cases "out=result")
    case True
    then show ?thesis using comma_guarded_phase_equiv_merge[of bits result guard rest]
      by (simp add: cell row comma_guarded_phase_equiv_def)
  next
    case False
    have swapped: "comma_guarded_phase_equiv (row#cell#rest) (cell#row#rest)"
      by (auto simp: comma_guarded_phase_equiv_def)
    show ?thesis
      using comma_sparse_equiv_trans[OF comma_sparse_equiv_cons[OF Cons.IH] swapped]
        False by (simp add: cell row)
  qed
qed

lemma comma_sparse_compact_equiv:
  "comma_guarded_phase_equiv (comma_sparse_compact rows) rows"
proof (induction rows)
  case Nil
  then show ?case by (simp add: comma_sparse_compact_def comma_sparse_equiv_refl)
next
  case (Cons cell rows)
  have left: "comma_guarded_phase_equiv (comma_sparse_compact (cell#rows))
      (cell#comma_sparse_compact rows)"
    using comma_sparse_insert_equiv by (simp add: comma_sparse_compact_def)
  have right: "comma_guarded_phase_equiv (cell#comma_sparse_compact rows) (cell#rows)"
    by (rule comma_sparse_equiv_cons[OF Cons.IH])
  show ?case by (rule comma_sparse_equiv_trans[OF left right])
qed

lemma comma_sparse_square_equiv:
  assumes eq: "list_all2 comma_guarded_phase_equiv rows actual"
  shows "list_all2 comma_guarded_phase_equiv (comma_sparse_square n rows)
    (map (\<lambda>left. comma_guarded_decade_join n left (comma_sparse_receive actual)) actual)"
proof -
  have length: "length rows = length actual"
    by (rule list_all2_lengthD[OF eq])
  have receive: "comma_guarded_phase_equiv (comma_sparse_receive rows child)
    (comma_sparse_receive actual child)" for child
  proof (cases "child<length rows")
    case True
    then show ?thesis using list_all2_nthD[OF eq True] length
      by (simp add: comma_sparse_receive_def)
  next
    case False
    then show ?thesis using length
      by (simp add: comma_sparse_receive_def comma_sparse_equiv_refl)
  qed
  show ?thesis
    unfolding comma_sparse_square_def
  proof (rule list_all2_all_nthI)
    show "length (map (\<lambda>left. comma_sparse_compact
        (comma_guarded_decade_join n left (comma_sparse_receive rows))) rows) =
      length (map (\<lambda>left. comma_guarded_decade_join n left (comma_sparse_receive actual)) actual)"
      using length by simp
  next
    fix i
    assume "i<length (map (\<lambda>left. comma_sparse_compact
      (comma_guarded_decade_join n left (comma_sparse_receive rows))) rows)"
    then have bound: "i<length rows" by simp
    have joined: "comma_guarded_phase_equiv
      (comma_guarded_decade_join n (rows!i) (comma_sparse_receive rows))
      (comma_guarded_decade_join n (actual!i) (comma_sparse_receive actual))"
      by (rule comma_guarded_phase_equiv_join[OF list_all2_nthD[OF eq bound] receive])
    show "comma_guarded_phase_equiv
      (map (\<lambda>left. comma_sparse_compact
        (comma_guarded_decade_join n left (comma_sparse_receive rows))) rows ! i)
      (map (\<lambda>left. comma_guarded_decade_join n left (comma_sparse_receive actual)) actual ! i)"
      using comma_sparse_equiv_trans[OF comma_sparse_compact_equiv joined] bound length by simp
  qed
qed

lemma comma_sparse_seed_equiv:
  assumes size: "length seeds = 46"
    and checked: "\<And>cid. cid<46 \<Longrightarrow>
      comma_guarded_phase_equiv (seeds!cid) (comma_guarded_bad_rows (comma_guarded_decade_atom cid))"
  shows "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_bad_levels 0)"
  using size checked unfolding comma_guarded_bad_levels.simps
  by (auto simp: list_all2_conv_all_nth nth_map nth_upt)

lemma comma_sparse_levels_equiv:
  assumes seed: "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_bad_levels 0)"
  shows "list_all2 comma_guarded_phase_equiv (comma_sparse_levels k seeds) (comma_guarded_bad_levels k)"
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

theorem comma_sparse_level_closes:
  assumes seed: "list_all2 comma_guarded_phase_equiv seeds (comma_guarded_bad_levels 0)"
    and closed: "comma_sparse_levels k seeds = replicate 46 []"
    and cid: "cid<46" and phase: "phase<924"
  shows "\<exists>elapsed terminal. comma_guarded_source_action k cid phase = Comma_Guarded_Stop elapsed terminal"
proof -
  have levels: "list_all2 comma_guarded_phase_equiv (replicate 46 []) (comma_guarded_bad_levels k)"
    using comma_sparse_levels_equiv[OF seed, of k] closed by simp
  have row: "comma_guarded_phase_equiv [] (comma_guarded_bad_levels k ! cid)"
    using list_all2_nthD[OF levels, of cid] cid by simp
  show ?thesis
    by (rule comma_guarded_phase_equiv_level_stop[OF comma_sparse_equiv_refl row cid phase])
qed

lemma comma_sparse_full_join_stop:
  "comma_guarded_decade_join n ((guard,Comma_Guarded_Stop elapsed terminal) # rest) right =
    (guard,Comma_Guarded_Stop elapsed terminal) # comma_guarded_decade_join n rest right"
  by (simp add: comma_guarded_decade_join_def)

ML_file "sparse_levels.ML"

ML \<open>
  val checked = @{thms comma_sparse_equiv_cons comma_sparse_insert_equiv comma_sparse_compact_equiv
    comma_sparse_equiv_refl comma_sparse_equiv_trans comma_sparse_square_equiv
    comma_sparse_seed_equiv comma_sparse_levels_equiv comma_sparse_level_closes comma_sparse_full_join_stop};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse dyadic level contract"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in sparse dyadic contract";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped sparse dyadic contract" else ();
\<close>


text \<open>A closed regression exercises merging, rotation, two different
continuations and the rejection of surviving Invalid support.\<close>

ML \<open>
  val ctxt = @{context};
  val issuer = Comma_Sparse_Levels.make ctxt "Comma_Symbolic_B32_Dyadic";
  val empty = @{term "[]::comma_guarded_row"};
  fun seed first second =
    HOLogic.mk_list @{typ comma_guarded_row} (first :: second :: replicate 44 empty);
  val live = seed @{term "[(2, Comma_Guarded_Live 1), (4, Comma_Guarded_Live 1)]::comma_guarded_row"}
    @{term "[(4, Comma_Guarded_Live 2)]::comma_guarded_row"};
  val levels = #compile issuer live;
  val first_join = hd (HOLogic.dest_list (Thm.term_of (Thm.rhs_of (nth levels 1))));
  val _ = if first_join aconv @{term "[(2, Comma_Guarded_Live 2)]::comma_guarded_row"}
    then () else error "Sparse dyadic join lost a receiving phase";
  val closed = #close issuer (List.last levels);
  val _ = if null (Thm_Deps.all_oracles [closed]) andalso not (Thm_Deps.has_skip_proof [closed])
    then () else error "Sparse dyadic fixture did not close with kernel evidence";
  val bad = seed @{term "[(1, Comma_Guarded_Invalid)]::comma_guarded_row"} empty;
  val bad_last = List.last (#compile issuer bad);
  val _ = (case Exn.capture (#close issuer) bad_last of
    Exn.Exn (ERROR "Live or Invalid support survives B32") => ()
  | Exn.Exn exn => Exn.reraise exn
  | Exn.Res _ => error "Sparse dyadic closure admitted Invalid support");
\<close>

end
