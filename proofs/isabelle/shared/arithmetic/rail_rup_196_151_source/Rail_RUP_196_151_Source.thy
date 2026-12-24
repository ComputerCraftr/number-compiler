theory Rail_RUP_196_151_Source
  imports Rail_RUP_196_151_Source_Data "Rail_RUP_Decode.Rail_RUP_Decode"
    "Rail_RUP_196_151_Pilot.Rail_RUP_196_151_Pilot"
begin

text \<open>The data are the concrete extracted row IDs and word table.
  Commitment bits are read from the retained database. The miter equality is kernel checked. The source
  extraction and equality of these data with a physical orbit are separate.\<close>

definition rail_196_151_source_bits :: "bool list" where
  "rail_196_151_source_bits = map (list_all snd) (takeWhile (\<lambda>xs. length xs = 1) rail_196_151_db)"

lemma rail_196_151_source_word_table_distinct:
  "distinct rail_196_151_source_words"
  unfolding rail_196_151_source_words_def by code_simp

lemma rail_196_151_source_word_id_injective:
  assumes "i < length rail_196_151_source_words" "j < length rail_196_151_source_words"
    and "rail_196_151_source_words ! i = rail_196_151_source_words ! j"
  shows "i = j"
  using nth_eq_iff_index_eq[OF rail_196_151_source_word_table_distinct assms(1,2)] assms(3)
  by blast

lemma rail_196_151_source_indices_valid:
  "list_all (\<lambda>(src,dst). list_all (\<lambda>x. x < length rail_196_151_source_words) src \<and>
      list_all (\<lambda>x. x < length rail_196_151_source_words) dst) rail_196_151_source_rows"
  unfolding rail_196_151_source_rows_def rail_196_151_source_anchor_def rail_196_151_source_entry_def rail_196_151_source_image_def rail_196_151_source_prefix_source_def rail_196_151_source_prefix_target_def rail_shared_anchor_rows_def rail_196_151_source_words_def by code_simp

lemma rail_196_151_source_nonempty_list:
  "list_all (\<lambda>row. fst row \<noteq> []) rail_196_151_source_rows"
  unfolding rail_196_151_source_rows_def rail_196_151_source_anchor_def rail_196_151_source_entry_def rail_196_151_source_image_def rail_196_151_source_prefix_source_def rail_196_151_source_prefix_target_def rail_shared_anchor_rows_def by code_simp

lemma rail_196_151_source_nonempty:
  assumes "i < length rail_196_151_source_rows"
  shows "fst (rail_196_151_source_rows ! i) \<noteq> []"
  using rail_196_151_source_nonempty_list nth_mem[OF assms]
  by (simp add: list_all_iff)

lemma rail_196_151_source_miter_eq:
  "rail_196_151_db = rail_nested_miter rail_196_151_source_bits
    (rail_index_bad rail_196_151_source_rows) (rail_index_blocks rail_196_151_source_rows)"
  using rail_196_151_source_row_lengths
  unfolding rail_196_151_db_def rail_196_151_source_bits_def rail_196_151_source_rows_def rail_196_151_source_anchor_def rail_196_151_source_entry_def rail_196_151_source_image_def rail_196_151_source_prefix_source_def rail_196_151_source_prefix_target_def rail_shared_anchor_rows_def
    rail_nested_miter_def rail_commitment_units_def rail_index_bad_def
    rail_index_blocks_def rail_index_groups_def rail_row_sizes_def rail_row_base_def
    rail_membership_edges_def rup_domain_def rup_forbidden_pairs_def
  by code_simp

lemmas rail_196_151_source_commitment_shape =
  rail_miter_commitment_shape[OF rail_196_151_source_miter_eq]

theorem rail_196_151_source_ids_included:
  "\<forall>i<length rail_196_151_source_rows.
    set (fst (rail_196_151_source_rows ! i)) \<subseteq> set (snd (rail_196_151_source_rows ! i))"
proof (rule rail_indexed_unsat_inclusion[OF rail_196_151_source_nonempty])
  fix v
  show "\<not> rup_model v (rail_nested_miter rail_196_151_source_bits
      (rail_index_bad rail_196_151_source_rows) (rail_index_blocks rail_196_151_source_rows))"
    using rail_196_151_unsatisfiable[of v] rail_196_151_source_miter_eq by simp
qed

definition rail_196_151_source_decoded_rows :: "(nat list list \<times> nat list list) list" where
  "rail_196_151_source_decoded_rows = rail_decode_rows ((!) rail_196_151_source_words)
    rail_196_151_source_rows"

theorem rail_196_151_source_words_included:
  "\<forall>i<length rail_196_151_source_decoded_rows.
    set (fst (rail_196_151_source_decoded_rows ! i)) \<subseteq>
    set (snd (rail_196_151_source_decoded_rows ! i))"
  unfolding rail_196_151_source_decoded_rows_def
  by (rule rail_decode_rows_mono[OF rail_196_151_source_ids_included])

text \<open>No theorem here identifies this finite extracted table with a
  physical seed orbit, establishes periodic prefix feedback, or justifies
  SHA-256 in HOL. Seed 196 cut 151 has separate physical HOL results.\<close>

ML \<open>
 val checked = @{thms rail_196_151_source_bits_def rail_196_151_source_commitment_shape
   rail_196_151_source_word_table_distinct rail_196_151_source_word_id_injective
   rail_196_151_source_indices_valid
   rail_196_151_source_nonempty_list rail_196_151_source_nonempty rail_196_151_source_miter_eq
   rail_196_151_source_ids_included rail_196_151_source_words_included};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
