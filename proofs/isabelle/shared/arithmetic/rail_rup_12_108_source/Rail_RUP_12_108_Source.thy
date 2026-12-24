theory Rail_RUP_12_108_Source
  imports Rail_RUP_12_108_Source_Data "Rail_RUP_Source_Generic.Rail_RUP_Source_Generic"
    "Rail_RUP_12_108_Blocked.Rail_RUP_12_108_Blocked"
begin

text \<open>This finite source table was extracted by executable code.
  The miter equality and inclusion are kernel obligations; no physical
  source refinement or hash theorem is asserted here.\<close>

definition rail_12_108_source_bits :: "bool list" where
  "rail_12_108_source_bits = map (list_all snd) (snd (hd rail_12_108_blocks))"

lemma rail_12_108_source_word_table_distinct:
  "distinct rail_12_108_source_words"
  unfolding rail_12_108_source_words_def by code_simp

lemma rail_12_108_source_word_id_injective:
  assumes "i < length rail_12_108_source_words" "j < length rail_12_108_source_words"
    and "rail_12_108_source_words ! i = rail_12_108_source_words ! j"
  shows "i = j"
  by (rule rail_word_table_injective[OF rail_12_108_source_word_table_distinct assms])

lemma rail_12_108_source_indices_valid:
  "list_all (\<lambda>(src,dst). list_all (\<lambda>x. x < length rail_12_108_source_words) src \<and>
      list_all (\<lambda>x. x < length rail_12_108_source_words) dst) rail_12_108_source_rows"
  unfolding rail_12_108_source_rows_def rail_12_108_source_anchor_def rail_12_108_source_entry_def rail_12_108_source_image_def rail_12_108_source_prefix_source_def rail_12_108_source_prefix_target_def rail_shared_anchor_rows_def rail_12_108_source_words_def by code_simp

lemma rail_12_108_source_nonempty_list:
  "list_all (\<lambda>row. fst row \<noteq> []) rail_12_108_source_rows"
  unfolding rail_12_108_source_rows_def rail_12_108_source_anchor_def rail_12_108_source_entry_def rail_12_108_source_image_def rail_12_108_source_prefix_source_def rail_12_108_source_prefix_target_def rail_shared_anchor_rows_def by code_simp

lemma rail_12_108_source_miter_eq:
  "rail_12_108_db = rail_nested_miter rail_12_108_source_bits
    (rail_index_bad rail_12_108_source_rows) (rail_index_blocks rail_12_108_source_rows)"
  using rail_12_108_source_row_lengths
  unfolding rail_12_108_db_def rail_12_108_blocks_def rail_12_108_source_bits_def rail_12_108_source_rows_def rail_12_108_source_anchor_def rail_12_108_source_entry_def rail_12_108_source_image_def rail_12_108_source_prefix_source_def rail_12_108_source_prefix_target_def rail_shared_anchor_rows_def
    rail_nested_miter_def rail_commitment_units_def rail_index_bad_def
    rail_index_blocks_def rail_index_groups_def rail_row_sizes_def rail_row_base_def
    rail_membership_edges_def rup_domain_def rup_forbidden_pairs_def
  by code_simp

lemmas rail_12_108_source_commitment_shape =
  rail_miter_commitment_shape[OF rail_12_108_source_miter_eq]

theorem rail_12_108_source_ids_included:
  "\<forall>i<length rail_12_108_source_rows.
    set (fst (rail_12_108_source_rows ! i)) \<subseteq> set (snd (rail_12_108_source_rows ! i))"
  by (rule rail_source_ids_included[OF rail_12_108_source_nonempty_list rail_12_108_source_miter_eq])
     (rule rail_12_108_full_unsatisfiable)

definition rail_12_108_source_decoded_rows :: "(nat list list \<times> nat list list) list" where
  "rail_12_108_source_decoded_rows = rail_decode_rows ((!) rail_12_108_source_words) rail_12_108_source_rows"

theorem rail_12_108_source_words_included:
  "\<forall>i<length rail_12_108_source_decoded_rows.
    set (fst (rail_12_108_source_decoded_rows ! i)) \<subseteq> set (snd (rail_12_108_source_decoded_rows ! i))"
  unfolding rail_12_108_source_decoded_rows_def
  by (rule rail_source_words_included[OF rail_12_108_source_ids_included])

ML \<open>
 val checked = @{thms rail_12_108_source_bits_def rail_12_108_source_commitment_shape
   rail_12_108_source_word_table_distinct rail_12_108_source_word_id_injective
   rail_12_108_source_indices_valid rail_12_108_source_nonempty_list rail_12_108_source_miter_eq
   rail_12_108_source_ids_included rail_12_108_source_words_included};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>

end
