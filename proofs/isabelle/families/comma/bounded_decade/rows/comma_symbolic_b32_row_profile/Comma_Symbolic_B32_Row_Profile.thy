theory Comma_Symbolic_B32_Row_Profile
  imports Comma_Symbolic_B32_Dyadic.Comma_Symbolic_B32_Dyadic
begin

text \<open>Compose independently checked per-row joins without repeating
source proof. Profiling below only observes literal data and contributes no
premise to the kernel theorem.\<close>

lemma comma_sparse_square_from_row_receipts:
  assumes "list_all2 (\<lambda>left result. comma_sparse_compact
    (comma_guarded_decade_join n left (comma_sparse_receive rows)) = result) rows results"
  shows "comma_sparse_square n rows = results"
proof -
  have rows_map: "list_all2 (\<lambda>left result. comma_sparse_compact
      (comma_guarded_decade_join n left (comma_sparse_receive receiver)) = result) inputs outputs
      \<Longrightarrow> map (\<lambda>left. comma_sparse_compact
        (comma_guarded_decade_join n left (comma_sparse_receive receiver))) inputs = outputs"
    for receiver inputs outputs
    by (induction rule: list_all2_induct) simp_all
  show ?thesis unfolding comma_sparse_square_def by (rule rows_map[OF assms])
qed

ML \<open>
structure Comma_Sparse_Row_Profile =
struct
  fun inspect span row_terms =
    let
      val rows = map HOLogic.dest_list (HOLogic.dest_list row_terms)
      val _ = if length rows = 46 then () else error "row profile requires 46 rows"
      fun number term = (case HOLogic.dest_number term of
          (typ,value) => if typ = @{typ nat} andalso value >= 0 then value
            else error "row profile expected natural numeral")
      fun cell term = let val (mask,out) = HOLogic.dest_prod term in (number mask,out) end
      val parsed = map (map cell) rows
      val full = IntInf.pow (2,924) - 1
      val shift = span mod 924
      val divisor = IntInf.pow (2,shift)
      fun rotate bits = IntInf.andb (IntInf.orb (IntInf.div (bits,divisor),
        IntInf.mod (bits,divisor) * IntInf.pow (2,924-shift)),full)
      fun metric (cid,entries) =
        let
          fun scan (mask,out) (lives,pairs,nonzero,invalid) =
            (case strip_comb out of
              (Const (name,_),[target]) =>
                if name = @{const_name Comma_Guarded_Live} then
                  let
                    val child = number target
                    val receiver = if child < IntInf.fromInt (length parsed)
                      then nth parsed (IntInf.toInt child)
                      else [(full,@{term Comma_Guarded_Invalid})]
                    val nonzero' = length (filter
                      (fn (tail,_) => IntInf.andb (mask,rotate tail) <> 0) receiver)
                  in (lives+1,pairs+length receiver,nonzero+nonzero',invalid) end
                else error "foreign live constructor in row profile"
            | (Const (name,_),[]) => if name = @{const_name Comma_Guarded_Invalid}
                then (lives,pairs,nonzero,invalid+1) else error "foreign nullary row outcome"
            | (Const (name,_),[_,_]) => if name = @{const_name Comma_Guarded_Stop}
                then (lives,pairs,nonzero,invalid) else error "foreign binary row outcome"
            | _ => error "nonliteral row outcome")
          val (lives,pairs,nonzero,invalid) = fold scan entries (0,0,0,0)
        in {cid=cid,cells=length entries,lives=lives,pairs=pairs,nonzero=nonzero,invalid=invalid} end
    in map_index metric parsed end
  fun report span rows = List.app (fn {cid,cells,lives,pairs,nonzero,invalid} =>
    Output.physical_stderr ("B32 row-profile span=" ^ Int.toString span ^
      " class=" ^ Int.toString cid ^ " cells=" ^ Int.toString cells ^
      " live=" ^ Int.toString lives ^ " candidate_intersections=" ^ Int.toString pairs ^
      " nonzero_intersections=" ^ Int.toString nonzero ^ " invalid=" ^ Int.toString invalid ^ "\n"))
    (inspect span rows)
end
\<close>

ML \<open>
  val ctxt = @{context};
  val empty = @{term "[]::comma_guarded_row"};
  val first = @{term "[(1,Comma_Guarded_Stop 0 (Comma_Terminal_Fork 2)),(2,Comma_Guarded_Live 1)]::comma_guarded_row"};
  val second = @{term "[(4,Comma_Guarded_Stop 0 Comma_Terminal_Landmine)]::comma_guarded_row"};
  val rows = HOLogic.mk_list @{typ comma_guarded_row} (first :: second :: replicate 44 empty);
  val stats = hd (Comma_Sparse_Row_Profile.inspect 1 rows);
  val _ = if #cells stats = 2 andalso #lives stats = 1 andalso #pairs stats = 1 andalso
      #nonzero stats = 1 then () else error "source row profile fixture changed";
  val compiler = Comma_Sparse_Levels.make_full ctxt "Comma_Symbolic_B32_Row_Profile";
  val row = #compact_join compiler 1 first rows;
  val _ = if null (Thm_Deps.all_oracles [row]) andalso not (Thm_Deps.has_skip_proof [row])
    then () else error "profile fixture uses oracle or skipped proof";
  val checked = @{thms comma_sparse_square_from_row_receipts};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Sparse row composition"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "sparse row composition uses oracle or skipped proof";
\<close>
end
