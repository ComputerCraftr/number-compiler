theory Even_Radix_Packed_Source_Alignment
  imports Even_Radix_Packed_Transport.Even_Radix_Packed_Transport
begin

text \<open>Finite source alignment only. The source equation includes the
high-side padding, and the trace includes the low-side zero cell. It is not a
source-issued endpoint or a claim about intermediate allocation or budgets.\<close>

lemma even_packed_forward_length:
  "length (fst (even_forward_pass b m digits incoming)) = length digits"
proof (induction digits arbitrary: incoming)
  case Nil
  then show ?case by simp
next
  case (Cons a digits)
  obtain out carry where pass:
    "even_forward_pass b m digits ((m*a+incoming) div b) = (out, carry)"
    by (cases "even_forward_pass b m digits ((m*a+incoming) div b)") simp
  have "length out = length digits"
    using Cons.IH[of "(m*a+incoming) div b"] by (simp only: pass fst_conv)
  then show ?case by (simp add: Let_def pass)
qed

lemma even_packed_trace_length:
  "length (even_h_pair_trace m d previous cells) = 2 * length cells + 2"
  by (induction cells arbitrary: previous)
    (auto simp: even_h_pair_digits_def Let_def split: prod.splits)

lemma even_packed_first_extended_length:
  "length (fst (even_forward_pass b m (even_unpack_cells b cells) 0) @
    [snd (even_forward_pass b m (even_unpack_cells b cells) 0)]) =
    2 * length cells + 1"
  by (simp add: even_packed_forward_length even_unpack_cells_width)

lemma even_packed_raw_and_trimmed_width:
  fixes m d :: nat and cells :: "nat list"
  defines "raw \<equiv> even_h_pair_trace m d (0,0) (even_packed_pairs (m*d) cells)"
  defines "low \<equiv> snd (even_low_trim raw)"
  shows "2 * length cells + 2 = fst (even_low_trim raw) +
    fst (even_low_trim (rev low)) + length (even_high_trim low)"
  using even_h_normalized_width_accounting
    [where m=m and d=d and cells="even_packed_pairs (m*d) cells"]
  by (simp add: raw_def low_def even_packed_trace_length even_packed_pairs_def)

theorem even_packed_source_triple_alignment:
  assumes m: "0 < m" and d: "0 < d"
    and bounds: "list_all (\<lambda>digit. digit < m*d) (even_unpack_cells (m*d) cells)"
    and inlet: "even_unpack_cells (m*d) cells =
      even_high_trim (rev (even_high_trim digits)) @ replicate n 0"
  shows "even_word_value (m*d)
      (even_word_reflected_step (m*d) m
        (even_word_reflected_step (m*d) m
          (even_word_reflected_step (m*d) m digits))) =
    m * even_word_value (m*d)
      (even_high_trim (snd (even_low_trim
        (even_h_pair_trace m d (0,0) (even_packed_pairs (m*d) cells)))))"
proof -
  have pair_bounds: "list_all (\<lambda>digit. digit < m*d)
      (even_pair_digits (even_packed_pairs (m*d) cells))"
    using bounds by (simp add: even_packed_pairs_digits)
  have pair_inlet: "even_pair_digits (even_packed_pairs (m*d) cells) =
      even_high_trim (rev (even_high_trim digits)) @ replicate n 0"
    using inlet by (simp add: even_packed_pairs_digits)
  show ?thesis
    using even_h_source_triple_value_padded[OF m d pair_bounds pair_inlet] .
qed

ML \<open>
  val checked = @{thms even_packed_forward_length even_packed_trace_length
    even_packed_first_extended_length even_packed_raw_and_trimmed_width
    even_packed_source_triple_alignment};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
  val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
