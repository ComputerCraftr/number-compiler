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

text \<open>These are sufficient arithmetic conditions for a supplied zero
frontier to settle after two ordered pairs. They do not assert a source
boundary or identify an executable implementation with this action.\<close>

lemma even_open_zero_frontier_shape:
  "even_open_triple m q 0 0 digit = (m*(digit mod q)) div q"
  by (simp add: even_open_triple_def)

lemma even_open_zero_frontier_small:
  fixes m q digit :: nat
  assumes multiplier: "0 < m" and divisor: "0 < q"
    and order: "m \<le> q" and small: "m*(m-1) < q"
  shows "even_open_triple m q 0 0 (even_open_triple m q 0 0 digit) = 0"
proof -
  let ?first = "(m*(digit mod q)) div q"
  have remainder: "digit mod q < q" by (rule mod_less_divisor[OF divisor])
  have product: "m*(digit mod q) < m*q"
    by (rule mult_strict_left_mono[OF remainder multiplier])
  have first: "?first < m" using product divisor
    by (simp add: div_less_iff_less_mult mult.commute)
  have first_q: "?first < q" using first order by arith
  have first_le: "?first \<le> m-1" using first multiplier by arith
  have bound: "m*?first \<le> m*(m-1)" by (rule mult_le_mono2[OF first_le])
  have below: "m*?first < q" using bound small by arith
  show ?thesis
    by (simp only: even_open_zero_frontier_shape mod_less[OF first_q] div_less[OF below])
qed

lemma even_open_zero_frontier_multiple:
  fixes m q k digit :: nat
  assumes divisor: "0 < q" and multiplier: "m = k*q+1" and divides: "q dvd k"
  shows "even_open_triple m q 0 0 (even_open_triple m q 0 0 digit) = 0"
proof -
  let ?r = "digit mod q"
  have qnz: "q \<noteq> 0" using divisor by simp
  have small: "?r < q" by (rule mod_less_divisor[OF divisor])
  have decompose: "m*?r = ?r+(k*?r)*q"
    unfolding multiplier by (simp add: algebra_simps)
  have first: "(m*?r) div q = k*?r"
    by (simp only: decompose div_mult_self1[OF qnz] div_less[OF small] add_0)
  have divisible: "q dvd k*?r" using divides by simp
  have residue: "(k*?r) mod q = 0" using divisible by simp
  show ?thesis
    by (simp add: even_open_zero_frontier_shape first residue)
qed

theorem even_open_zero_frontier_certificate:
  fixes radix m q digit exterior :: nat
  assumes multiplier: "0 < m" and divisor: "0 < q"
    and radix: "radix = m*q" and digit: "digit < radix"
    and admitted: "q=1 \<or> (m \<le> q \<and> m*(m-1) < q) \<or>
      (\<exists>k. m=k*q+1 \<and> q dvd k)"
  shows "m dvd radix" "radix div m = q"
    "even_open_triple m q 0 0 0 = 0"
    "even_open_triple m q 0 0 (even_open_triple m q 0 0 digit) = 0"
    "hd (even_h_pair_digits m q (0,0)
      (even_open_triple m q 0 0 digit,exterior)) = 0"
proof -
  have settled: "even_open_triple m q 0 0 (even_open_triple m q 0 0 digit) = 0"
  proof (cases "q=1")
    case True then show ?thesis by (simp add: even_open_triple_def)
  next
    case False
    from admitted False consider
      (small) "m \<le> q" "m*(m-1) < q"
    | (multiple) k where "m=k*q+1" "q dvd k" by blast
    then show ?thesis
    proof cases
      case small
      show ?thesis by (rule even_open_zero_frontier_small[OF multiplier divisor small])
    next
      case multiple
      show ?thesis by (rule even_open_zero_frontier_multiple[OF divisor multiple])
    qed
  qed
  show "m dvd radix" by (simp add: radix)
  show "radix div m = q" using multiplier by (simp add: radix)
  show "even_open_triple m q 0 0 0 = 0" by (simp add: even_open_triple_def)
  show "even_open_triple m q 0 0 (even_open_triple m q 0 0 digit) = 0" by (rule settled)
  show "hd (even_h_pair_digits m q (0,0)
      (even_open_triple m q 0 0 digit,exterior)) = 0"
    by (simp only: even_open_two_adjacent list.sel settled)
qed

text \<open>A finite open window uses only the supplied triples and discards
two exterior positions per pair. The two-periodic suffix is source data;
its local equations do not assert an unbounded or executable source.\<close>

fun even_open_windows :: "nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "even_open_windows m q [] = []"
| "even_open_windows m q [a] = []"
| "even_open_windows m q [a,b] = []"
| "even_open_windows m q (a#b#c#rest) =
    even_open_triple m q a b c # even_open_windows m q (b#c#rest)"

fun even_open_alternating :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "even_open_alternating a b 0 = []"
| "even_open_alternating a b (Suc n) = a # even_open_alternating b a n"

lemma even_open_alternating_length [simp]:
  "length (even_open_alternating a b n) = n"
  by (induction n arbitrary: a b) simp_all

lemma even_open_alternating_windows:
  assumes ab: "even_open_triple m q a b a = b"
    and ba: "even_open_triple m q b a b = a"
  shows "even_open_windows m q (even_open_alternating a b (n+2)) =
    even_open_alternating b a n"
  using ab ba
proof (induction n arbitrary: a b)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case using Suc.IH[OF Suc.prems(2) Suc.prems(1)] Suc.prems
    by (simp add: add_2_eq_Suc')
qed

lemma even_open_alternating_boundary:
  assumes first: "even_open_triple m q 0 a b = a"
    and ab: "even_open_triple m q a b a = b"
    and ba: "even_open_triple m q b a b = a"
  shows "even_open_windows m q (0 # even_open_alternating a b (n+2)) =
    even_open_alternating a b (n+1)"
  using even_open_alternating_windows[where n=n, OF ab ba] first
  by (simp add: add_2_eq_Suc')

lemma even_open_guarded_motif_step:
  assumes front: "even_open_triple m q 0 0 a = 0"
    and first: "even_open_triple m q 0 a b = a"
    and ab: "even_open_triple m q a b a = b"
    and ba: "even_open_triple m q b a b = a"
  shows "even_open_windows m q (replicate (P+2) 0 @ even_open_alternating a b (L+2)) =
    replicate (P+1) 0 @ even_open_alternating a b (L+1)"
proof (induction P)
  case 0
  show ?case using even_open_alternating_boundary[where n=L, OF first ab ba] front by simp
next
  case (Suc P)
  show ?case using Suc.IH by (simp add: add_Suc_right even_open_triple_def)
qed

theorem even_open_guarded_motif_iterate:
  assumes front: "even_open_triple m q 0 0 a = 0"
    and first: "even_open_triple m q 0 a b = a"
    and ab: "even_open_triple m q a b a = b"
    and ba: "even_open_triple m q b a b = a"
    and zero_guard: "t < P" and suffix_guard: "t < L"
  shows "(even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_alternating a b L) =
    replicate (P-t) 0 @ even_open_alternating a b (L-t)"
  using zero_guard suffix_guard
proof (induction t arbitrary: P L)
  case 0
  then show ?case by simp
next
  case (Suc t)
  have P: "P = (P-2)+2" using Suc.prems(1) by arith
  have L: "L = (L-2)+2" using Suc.prems(2) by arith
  have pg: "t < (P-2)+1" using Suc.prems(1) by arith
  have lg: "t < (L-2)+1" using Suc.prems(2) by arith
  have source: "replicate P 0 @ even_open_alternating a b L =
      replicate ((P-2)+2) 0 @ even_open_alternating a b ((L-2)+2)"
    using P L by metis
  have step: "even_open_windows m q
      (replicate P 0 @ even_open_alternating a b L) =
      replicate ((P-2)+1) 0 @ even_open_alternating a b ((L-2)+1)"
    using even_open_guarded_motif_step[where P="P-2" and L="L-2", OF front first ab ba]
      source by metis
  have pg_eq: "(P-2)+1-t = P-Suc t" using Suc.prems(1) by arith
  have lg_eq: "(L-2)+1-t = L-Suc t" using Suc.prems(2) by arith
  note rest = Suc.IH[where P="(P-2)+1" and L="(L-2)+1", OF pg lg]
  show ?case
    by (simp only: funpow_Suc_right comp_apply step rest pg_eq lg_eq)
qed

corollary even_open_guarded_motif_width:
  assumes front: "even_open_triple m q 0 0 a = 0"
    and first: "even_open_triple m q 0 a b = a"
    and ab: "even_open_triple m q a b a = b"
    and ba: "even_open_triple m q b a b = a"
    and zero_guard: "t < P" and suffix_guard: "t < L"
  shows "length ((even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_alternating a b L)) = P+L-2*t"
proof -
  have crop: "length ((even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_alternating a b L)) = (P-t)+(L-t)"
    by (simp only: even_open_guarded_motif_iterate[OF front first ab ba zero_guard suffix_guard]
      length_append length_replicate even_open_alternating_length)
  show ?thesis using crop zero_guard suffix_guard by arith
qed

ML \<open>
 val checked = @{thms even_open_two_adjacent even_open_odd_tail
   even_open_right_exterior_independent even_open_zero_frontier_shape
   even_open_zero_frontier_small even_open_zero_frontier_multiple even_open_zero_frontier_certificate
   even_open_windows.simps even_open_alternating.simps even_open_alternating_windows
   even_open_alternating_length even_open_alternating_boundary even_open_guarded_motif_step
   even_open_guarded_motif_iterate even_open_guarded_motif_width};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
