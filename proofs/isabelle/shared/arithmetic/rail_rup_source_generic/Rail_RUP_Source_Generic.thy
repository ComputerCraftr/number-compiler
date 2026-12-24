theory Rail_RUP_Source_Generic
  imports "Rail_RUP_Decode.Rail_RUP_Decode"
begin

text \<open>Use a checked unsatisfiable database and a checked equality with
  the indexed miter to derive finite row inclusion. Source extraction and
  physical evolution are separate obligations.\<close>

lemma rail_source_nonempty_index:
  assumes nonempty: "list_all (\<lambda>row. fst row \<noteq> []) rows"
    and bound: "i < length rows"
  shows "fst (rows ! i) \<noteq> []"
  using nonempty nth_mem[OF bound] by (simp add: list_all_iff)

theorem rail_source_ids_included:
  assumes nonempty: "list_all (\<lambda>row. fst row \<noteq> []) rows"
    and same: "db = rail_nested_miter bits (rail_index_bad rows) (rail_index_blocks rows)"
    and unsat: "\<And>v. \<not> rup_model v db"
  shows "\<forall>i<length rows. set (fst (rows ! i)) \<subseteq> set (snd (rows ! i))"
proof (rule rail_indexed_unsat_inclusion)
  fix i
  assume "i < length rows"
  then show "fst (rows ! i) \<noteq> []" by (rule rail_source_nonempty_index[OF nonempty])
next
  fix v
  show "\<not> rup_model v (rail_nested_miter bits (rail_index_bad rows) (rail_index_blocks rows))"
    using unsat[of v] same by simp
qed

lemma rail_word_table_injective:
  assumes distinct: "distinct words" and i: "i < length words" and j: "j < length words"
    and equal: "words ! i = words ! j"
  shows "i = j"
  using nth_eq_iff_index_eq[OF distinct i j] equal by blast

theorem rail_source_words_included:
  assumes ids: "\<forall>i<length rows. set (fst (rows ! i)) \<subseteq> set (snd (rows ! i))"
  shows "\<forall>i<length (rail_decode_rows ((!) words) rows).
    set (fst (rail_decode_rows ((!) words) rows ! i)) \<subseteq>
    set (snd (rail_decode_rows ((!) words) rows ! i))"
  by (rule rail_decode_rows_mono[OF ids])

ML \<open>
 val checked = @{thms rail_source_nonempty_index rail_source_ids_included
   rail_word_table_injective rail_source_words_included};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
