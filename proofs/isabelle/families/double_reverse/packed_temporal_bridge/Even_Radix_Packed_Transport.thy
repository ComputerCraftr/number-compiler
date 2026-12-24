theory Even_Radix_Packed_Transport
  imports Even_Radix_Finite_Word.Even_Radix_Finite_Word
begin

text \<open>A finite packed-word transport, not a source issuer. Cells are
least-significant digit first: the low digit is the remainder modulo the
radix and the high digit is the quotient. The final zero cell and its output
are retained; dropping either requires a separate physical boundary proof.\<close>

definition even_packed_pairs :: "nat \<Rightarrow> nat list \<Rightarrow> (nat \<times> nat) list" where
  "even_packed_pairs b cells = map (\<lambda>cell. (cell mod b, cell div b)) cells"

lemma even_packed_pairs_digits:
  "even_pair_digits (even_packed_pairs b cells) = even_unpack_cells b cells"
  by (simp add: even_packed_pairs_def even_unpack_pair_digits)

lemma even_unpack_append:
  "even_unpack_cells b (left @ right) =
    even_unpack_cells b left @ even_unpack_cells b right"
  by (induction left) simp_all

lemma even_packed_pairs_append:
  "even_packed_pairs b (left @ right) =
    even_packed_pairs b left @ even_packed_pairs b right"
  by (simp add: even_packed_pairs_def)

text \<open>The seam is the actual preceding packed cell. Concatenating two
independently zero-initialised traces would replace that seam and is not this
action.\<close>

lemma even_packed_trace_seam:
  "even_h_pair_trace m d previous (left @ right) =
    (if left = [] then even_h_pair_trace m d previous right
     else take (2 * length left) (even_h_pair_trace m d previous left) @
       even_h_pair_trace m d (last left) right)"
  by (induction left arbitrary: previous)
    (auto simp: even_h_pair_digits_def Let_def split: prod.splits list.splits)

theorem even_packed_transport_two_pass:
  assumes "0 < m" "0 < d"
    "list_all (\<lambda>digit. digit < m*d) (even_unpack_cells (m*d) cells)"
  defines "source \<equiv> even_unpack_cells (m*d) cells"
  defines "first \<equiv> even_forward_pass (m*d) m source 0"
  defines "extended \<equiv> fst first @ [snd first]"
  defines "second \<equiv> even_reverse_pass (m*d) m extended 0"
  shows "even_h_pair_trace m d (0,0) (even_packed_pairs (m*d) cells) =
    snd second # fst second"
  using even_h_packed_finite_two_pass[of m d "even_packed_pairs (m*d) cells"]
    assms by (simp add: even_packed_pairs_digits source_def first_def extended_def second_def)

ML \<open>
  val checked = @{thms even_packed_pairs_digits even_unpack_append
    even_packed_pairs_append even_packed_trace_seam even_packed_transport_two_pass};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
