theory Rail_RUP_Decode
  imports "Rail_RUP_Indexed_Encoding.Rail_RUP_Indexed_Encoding"
begin

definition rail_decode_rows :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a list \<times> 'a list) list \<Rightarrow>
    ('b list \<times> 'b list) list" where
  "rail_decode_rows f rows = map (\<lambda>row. (map f (fst row), map f (snd row))) rows"

lemma rail_decode_rows_mono:
  assumes included: "\<forall>i<length rows. set (fst (rows ! i)) \<subseteq> set (snd (rows ! i))"
  shows "\<forall>i<length (rail_decode_rows f rows).
    set (fst (rail_decode_rows f rows ! i)) \<subseteq> set (snd (rail_decode_rows f rows ! i))"
proof (intro allI impI)
  fix i
  assume bound: "i < length (rail_decode_rows f rows)"
  have idx: "i < length rows" using bound by (simp add: rail_decode_rows_def)
  have ids: "set (fst (rows ! i)) \<subseteq> set (snd (rows ! i))"
    using included idx by blast
  have images: "f ` set (fst (rows ! i)) \<subseteq> f ` set (snd (rows ! i))"
    by (rule image_mono[OF ids])
  show "set (fst (rail_decode_rows f rows ! i)) \<subseteq> set (snd (rail_decode_rows f rows ! i))"
    using images idx by (simp add: rail_decode_rows_def nth_map)
qed

ML \<open>
 val checked = @{thms rail_decode_rows_mono};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
