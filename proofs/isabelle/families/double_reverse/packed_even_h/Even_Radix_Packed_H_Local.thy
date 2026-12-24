theory Even_Radix_Packed_H_Local
  imports Shared_Carry_Dynamics.Shared_Carry_Tape
begin

text \<open>Local mixed-radix digit bounds for a supplied ordinary arithmetic
multiplier. No finite-source seam, normalization, chronology or native-code
refinement is claimed by this standalone local arithmetic.\<close>

lemma even_h_mixed_digit_bound:
  fixes m d x c :: nat
  assumes m: "0 < m" and d: "0 < d" and carry: "c < m"
  shows "m * (x mod d) + c < m * d"
proof -
  have rest: "x mod d < d" using d by simp
  have first: "m * (x mod d) + c < m * (x mod d) + m"
    using carry by simp
  have second: "m * (x mod d) + m = m * Suc (x mod d)"
    by (simp add: algebra_simps)
  have third: "m * Suc (x mod d) \<le> m * d"
    by (rule mult_left_mono) (use rest in simp_all)
  show ?thesis using first second third by linarith
qed

lemma even_h_port_quotient_bound:
  fixes m d x :: nat
  assumes "0 < d" "x < m * d"
  shows "x div d < m"
  using assms by (simp add: div_less_iff_less_mult mult.commute)

lemma even_h_port_remainder_bound:
  fixes d x :: nat
  assumes "0 < d"
  shows "x mod d < d"
  using assms by simp

ML \<open>
 val checked = @{thms even_h_mixed_digit_bound even_h_port_quotient_bound
   even_h_port_remainder_bound};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
