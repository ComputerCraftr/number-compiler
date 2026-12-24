theory Even_Radix_Open_Pair
  imports Even_Radix_Finite_Word.Even_Radix_Finite_Word
begin

text \<open>Local ordered pair response on supplied interior digits.  The
caller owns the finite window and its two exterior positions; neither a
period nor an infinite-source endpoint follows from this definition.\<close>

definition even_open_triple :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "even_open_triple m d a b c =
    m * ((m * (b mod d) + a div d) mod d) +
      (m * (c mod d) + b div d) div d"

lemma even_open_two_adjacent:
  "even_h_pair_digits m d (a,b) (c,e) =
    [even_open_triple m d a b c, even_open_triple m d b c e]"
  by (simp add: even_h_pair_digits_def even_open_triple_def Let_def)

lemma even_open_odd_tail:
  "hd (even_h_pair_digits m d (a,b) (c,0)) = even_open_triple m d a b c"
  by (simp add: even_open_two_adjacent)

lemma even_open_right_exterior_independent:
  "hd (even_h_pair_digits m d (a,b) (c,e)) =
    hd (even_h_pair_digits m d (a,b) (c,f))"
  by (simp add: even_open_two_adjacent)

ML \<open>
 val checked = @{thms even_open_two_adjacent even_open_odd_tail
   even_open_right_exterior_independent};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
