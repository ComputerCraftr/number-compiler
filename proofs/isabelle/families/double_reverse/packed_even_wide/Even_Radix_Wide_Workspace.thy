theory Even_Radix_Wide_Workspace
  imports Even_Radix_Chart_Issuer.Even_Radix_Chart_Issuer
    Even_Radix_Value_Bounds.Even_Radix_Value_Bounds
begin

text \<open>Logical width and workspace arithmetic for a bounded pair trace.
This does not identify C++ or Python object sizes, establish allocator-byte
accounting, or refine the native implementation.\<close>

lemma even_h_pair_trace_length:
  "length (even_h_pair_trace m d previous cells) = 2 * (length cells + 1)"
  by (induction cells arbitrary: previous)
    (auto simp: even_h_pair_digits_def Let_def split: prod.splits)

lemma even_h_pair_workspace_bound:
  assumes "length cells \<le> limit"
  shows "length (even_h_pair_trace m d previous cells) \<le> 2 * (limit + 1)"
  using assms by (simp add: even_h_pair_trace_length)

lemma even_wide_fixed_array_bound:
  assumes "length cells \<le> 256"
  shows "length (even_h_pair_trace m d previous cells) \<le> 514"
  using even_h_pair_workspace_bound[OF assms, of m d previous] by simp

lemma even_wide_first_physical_bound:
  assumes "0 < m" "0 < d" "m*d \<le> 16"
      "list_all (\<lambda>digit. digit < m*d) digits" "length digits \<le> 512"
  shows "even_word_value (m*d) (even_word_reflected_step (m*d) m digits) < 2^2052"
proof -
  have bound: "even_word_value (m*d)
      ((even_word_reflected_step (m*d) m ^^ 1) digits) < 2^2052"
    by (rule even_radix_word_physical_bit_bound[where n=1 and limit=513 and q=4])
      (use assms in auto)
  show ?thesis using bound by simp
qed

lemma even_wide_first_chart_bound:
  assumes "0 < m" "0 < d" "m*d \<le> 16"
      "list_all (\<lambda>digit. digit < m*d) digits" "length digits \<le> 512"
  shows "even_word_value (m*d) (even_word_reflected_step (m*d) m digits) div m < 2^2052"
  using even_wide_first_physical_bound[OF assms] div_le_dividend[of
    "even_word_value (m*d) (even_word_reflected_step (m*d) m digits)" m]
  by linarith

lemma even_wide_pair_cursor_safe:
  fixes parity pairs total :: nat
  assumes bit: "parity \<le> 1" and remain: "pairs < total"
  defines "read \<equiv> parity + 2*pairs"
    and "written \<equiv> parity + pairs"
    and "width \<equiv> parity + 2*total"
  shows "written \<le> read" and "read + 1 < width"
proof -
  show "written \<le> read" unfolding read_def written_def by linarith
  show "read + 1 < width" unfolding read_def width_def using remain by linarith
qed

lemma even_wide_logical_reservation:
  "2 * (256 + 1) + 5 * (256 + 1) + 4 * (256 + 1) = (2827::nat)"
  by simp

ML \<open>
 val checked = @{thms even_h_pair_trace_length even_h_pair_workspace_bound
   even_wide_fixed_array_bound even_wide_first_physical_bound
   even_wide_first_chart_bound even_wide_pair_cursor_safe
   even_wide_logical_reservation};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
