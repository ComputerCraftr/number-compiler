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

text \<open>An indexed finite source handles any ordered cycle length. The
caller supplies the checked local response for precisely the demanded cells;
no assertion is made about cells beyond the supplied word.\<close>

fun even_open_indexed :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat list" where
  "even_open_indexed f 0 = []"
| "even_open_indexed f (Suc n) = f 0 # even_open_indexed (f \<circ> Suc) n"

lemma even_open_indexed_length [simp]: "length (even_open_indexed f n) = n"
  by (induction n arbitrary: f) simp_all

lemma even_open_indexed_windows:
  assumes cells: "\<And>i. i < n \<Longrightarrow>
    even_open_triple m q (f i) (f (Suc i)) (f (Suc (Suc i))) = f (Suc i)"
  shows "even_open_windows m q (even_open_indexed f (n+2)) =
    even_open_indexed (f \<circ> Suc) n"
  using cells
proof (induction n arbitrary: f)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have first: "even_open_triple m q (f 0) (f (Suc 0)) (f (Suc (Suc 0))) = f (Suc 0)"
    by (rule Suc.prems) simp
  have rest: "even_open_windows m q (even_open_indexed (f \<circ> Suc) (n+2)) =
      even_open_indexed ((f \<circ> Suc) \<circ> Suc) n"
    by (rule Suc.IH) (simp only: comp_apply; intro Suc.prems; simp)
  show ?case using first rest by (simp add: add_2_eq_Suc' comp_def)
qed

lemma even_open_alternating_indexed:
  "even_open_indexed (\<lambda>i. if even i then a else b) n = even_open_alternating a b n"
proof (induction n arbitrary: a b)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have shift: "((\<lambda>i. if even i then a else b) \<circ> Suc) =
      (\<lambda>i. if even i then b else a)"
    by (rule ext) (simp add: comp_def)
  show ?case by (simp only: even_open_indexed.simps even_open_alternating.simps
      even_zero if_True shift Suc.IH)
qed

lemma even_open_alternating_windows:
  assumes ab: "even_open_triple m q a b a = b"
    and ba: "even_open_triple m q b a b = a"
  shows "even_open_windows m q (even_open_alternating a b (n+2)) =
    even_open_alternating b a n"
proof -
  let ?f = "\<lambda>i. if even i then a else b"
  have cells: "even_open_triple m q (?f i) (?f (Suc i)) (?f (Suc (Suc i))) = ?f (Suc i)" for i
    by (cases "even i") (simp_all add: ab ba)
  have shift: "(?f \<circ> Suc) = (\<lambda>i. if even i then b else a)"
    by (rule ext) (simp add: comp_def)
  show ?thesis using even_open_indexed_windows[where f="?f" and n=n, OF cells]
    by (simp only: even_open_alternating_indexed shift)
qed

corollary even_open_cyclic_windows:
  fixes period :: "nat list"
  assumes nonempty: "period \<noteq> []"
    and cells: "\<And>i. i < n \<Longrightarrow>
      even_open_triple m q (period ! (i mod length period))
        (period ! (Suc i mod length period))
        (period ! (Suc (Suc i) mod length period)) =
        period ! (Suc i mod length period)"
  shows "even_open_windows m q
      (even_open_indexed (\<lambda>i. period ! (i mod length period)) (n+2)) =
    even_open_indexed (\<lambda>i. period ! (Suc i mod length period)) n"
  using even_open_indexed_windows[where f="\<lambda>i. period ! (i mod length period)" and n=n, OF cells]
  by (simp only: comp_def)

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

text \<open>Two checked zero seams and the supplied finite ordered cells
admit the residual prefix and tail for every funded pair. The suffix may end
in a partial copy of its cycle; no further digit is requested.\<close>

lemma even_open_indexed_boundary:
  assumes first: "even_open_triple m q 0 (f 0) (f 1) = f 0"
    and cells: "\<And>i. i < n \<Longrightarrow>
      even_open_triple m q (f i) (f (Suc i)) (f (Suc (Suc i))) = f (Suc i)"
  shows "even_open_windows m q (0 # even_open_indexed f (n+2)) =
    even_open_indexed f (n+1)"
  using even_open_indexed_windows[where f=f and n=n, OF cells] first
  by (simp add: add_2_eq_Suc' comp_def)

lemma even_open_guarded_indexed_step:
  assumes front: "even_open_triple m q 0 0 (f 0) = 0"
    and first: "even_open_triple m q 0 (f 0) (f 1) = f 0"
    and cells: "\<And>i. i < L \<Longrightarrow>
      even_open_triple m q (f i) (f (Suc i)) (f (Suc (Suc i))) = f (Suc i)"
  shows "even_open_windows m q (replicate (P+2) 0 @ even_open_indexed f (L+2)) =
    replicate (P+1) 0 @ even_open_indexed f (L+1)"
proof (induction P)
  case 0
  show ?case using even_open_indexed_boundary[where f=f and n=L, OF first cells] front by simp
next
  case (Suc P)
  show ?case using Suc.IH by (simp add: add_Suc_right even_open_triple_def)
qed

theorem even_open_guarded_indexed_iterate:
  assumes front: "even_open_triple m q 0 0 (f 0) = 0"
    and first: "even_open_triple m q 0 (f 0) (f 1) = f 0"
    and cells: "\<And>i. i+2 < L \<Longrightarrow>
      even_open_triple m q (f i) (f (Suc i)) (f (Suc (Suc i))) = f (Suc i)"
    and zero_guard: "t < P" and suffix_guard: "t < L"
  shows "(even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_indexed f L) =
    replicate (P-t) 0 @ even_open_indexed f (L-t)"
  using zero_guard suffix_guard cells
proof (induction t arbitrary: P L)
  case 0
  then show ?case by simp
next
  case (Suc t)
  have P: "P = (P-2)+2" using Suc.prems(1) by arith
  have L: "L = (L-2)+2" using Suc.prems(2) by arith
  have pg: "t < (P-2)+1" using Suc.prems(1) by arith
  have lg: "t < (L-2)+1" using Suc.prems(2) by arith
  have local_cells: "even_open_triple m q (f i) (f (Suc i)) (f (Suc (Suc i))) = f (Suc i)"
    if "i < L-2" for i
    by (rule Suc.prems(3)) (use that in arith)
  have source: "replicate P 0 @ even_open_indexed f L =
      replicate ((P-2)+2) 0 @ even_open_indexed f ((L-2)+2)"
    using P L by metis
  have step: "even_open_windows m q (replicate P 0 @ even_open_indexed f L) =
      replicate ((P-2)+1) 0 @ even_open_indexed f ((L-2)+1)"
    using even_open_guarded_indexed_step[where f=f and P="P-2" and L="L-2", OF front first local_cells]
      source by metis
  have pg_eq: "(P-2)+1-t = P-Suc t" using Suc.prems(1) by arith
  have lg_eq: "(L-2)+1-t = L-Suc t" using Suc.prems(2) by arith
  have rest: "(even_open_windows m q ^^ t)
      (replicate ((P-2)+1) 0 @ even_open_indexed f ((L-2)+1)) =
      replicate (((P-2)+1)-t) 0 @ even_open_indexed f (((L-2)+1)-t)"
  proof (rule Suc.IH[OF pg lg])
    fix j
    assume j: "j+2 < (L-2)+1"
    have in_range: "j+2 < L" using j Suc.prems(2) by arith
    show "even_open_triple m q (f j) (f (Suc j)) (f (Suc (Suc j))) = f (Suc j)"
      by (rule Suc.prems(3)[OF in_range])
  qed
  show ?case by (simp only: funpow_Suc_right comp_apply step rest pg_eq lg_eq)
qed

corollary even_open_guarded_indexed_width:
  assumes front: "even_open_triple m q 0 0 (f 0) = 0"
    and first: "even_open_triple m q 0 (f 0) (f 1) = f 0"
    and cells: "\<And>i. i+2 < L \<Longrightarrow>
      even_open_triple m q (f i) (f (Suc i)) (f (Suc (Suc i))) = f (Suc i)"
    and zero_guard: "t < P" and suffix_guard: "t < L"
  shows "length ((even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_indexed f L)) = P+L-2*t"
proof -
  have crop: "length ((even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_indexed f L)) = (P-t)+(L-t)"
    by (simp only: even_open_guarded_indexed_iterate[where f=f, OF front first cells zero_guard suffix_guard]
      length_append length_replicate even_open_indexed_length)
  show ?thesis using crop zero_guard suffix_guard by arith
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
proof -
  let ?f = "\<lambda>i. if even i then a else b"
  have cells: "even_open_triple m q (?f i) (?f (Suc i)) (?f (Suc (Suc i))) = ?f (Suc i)" for i
    by (cases "even i") (simp_all add: ab ba)
  have ffront: "even_open_triple m q 0 0 (?f 0) = 0" by (simp add: front)
  have ffirst: "even_open_triple m q 0 (?f 0) (?f 1) = ?f 0" by (simp add: first)
  note exact = even_open_guarded_indexed_iterate[where f="?f" and L=L and P=P and t=t]
  show ?thesis
    using exact[OF ffront ffirst cells zero_guard suffix_guard]
    by (simp only: even_open_alternating_indexed even_zero if_True even_Suc)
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

text \<open>The finite periodicity scan compares each source digit to the
digit one period earlier. Its conclusion covers exactly the acquired suffix,
including a partial final copy. The cell premises are the ordered cyclic
checks; their executable implementation remains a separate refinement.\<close>

lemma even_open_indexed_nth:
  assumes "i < n"
  shows "even_open_indexed f n ! i = f i"
  using assms
proof (induction n arbitrary: f i)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (cases i) (simp_all add: comp_def)
qed

lemma even_open_indexed_take:
  "take k (even_open_indexed f n) = even_open_indexed f (min k n)"
proof (induction n arbitrary: f k)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (cases k) (simp_all add: comp_def)
qed

text \<open>A stationary supplied suffix needs no periodic extension: each
checked interior cell refers only to digits in the finite source.\<close>
theorem even_open_stationary_source_response:
  fixes word :: "nat list"
  assumes zero_guard: "t < P" and suffix_guard: "t < length word"
    and front: "even_open_triple m q 0 0 (word ! 0) = 0"
    and first: "even_open_triple m q 0 (word ! 0) (word ! 1) = word ! 0"
    and cells: "\<And>i. i+2 < length word \<Longrightarrow>
      even_open_triple m q (word ! i) (word ! (Suc i)) (word ! (Suc (Suc i))) =
        word ! (Suc i)"
  shows "(even_open_windows m q ^^ t) (replicate P 0 @ word) =
      replicate (P-t) 0 @ take (length word-t) word"
    "length ((even_open_windows m q ^^ t) (replicate P 0 @ word)) = P+length word-2*t"
proof -
  let ?f = "\<lambda>i. word ! i"
  have source: "word = even_open_indexed ?f (length word)"
  proof (rule nth_equalityI)
    show "length word = length (even_open_indexed ?f (length word))" by simp
    fix i assume bound: "i < length word"
    show "word ! i = even_open_indexed ?f (length word) ! i"
      by (simp only: even_open_indexed_nth[OF bound])
  qed
  have prefix: "take (length word-t) word = even_open_indexed ?f (length word-t)"
    using arg_cong[OF source, of "take (length word-t)"]
    by (simp add: even_open_indexed_take)
  have response: "(even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_indexed ?f (length word)) =
      replicate (P-t) 0 @ even_open_indexed ?f (length word-t)"
    by (rule even_open_guarded_indexed_iterate[where f="?f" and L="length word" and m=m and q=q, OF front first cells zero_guard suffix_guard])
  show "(even_open_windows m q ^^ t) (replicate P 0 @ word) =
      replicate (P-t) 0 @ take (length word-t) word"
    by (subst prefix, subst (1) source, rule response)
  show "length ((even_open_windows m q ^^ t) (replicate P 0 @ word)) = P+length word-2*t"
    by (subst (1) source, rule even_open_guarded_indexed_width[where f="?f" and L="length word" and m=m and q=q, OF front first cells zero_guard suffix_guard])
qed

lemma even_open_period_scan_index:
  fixes word :: "nat list" and p i :: nat
  assumes positive: "0 < p"
    and scan: "\<And>j. p \<le> j \<Longrightarrow> j < length word \<Longrightarrow> word ! j = word ! (j-p)"
    and bound: "i < length word"
  shows "word ! i = word ! (i mod p)"
  using bound
proof (induction i rule: less_induct)
  case (less i)
  show ?case
  proof (cases "i < p")
    case True
    then show ?thesis by simp
  next
    case False
    have smaller: "i-p < i" using False positive by arith
    have under: "i-p < length word" using smaller less.prems by arith
    have restore_index: "(i-p)+p = i" using False by arith
    have residue: "i mod p = (i-p) mod p"
    proof -
      have "i mod p = ((i-p)+p) mod p" by (simp only: restore_index)
      also have "... = (i-p) mod p" by simp
      finally show ?thesis .
    qed
    have prev: "word ! (i-p) = word ! ((i-p) mod p)"
      by (rule less.IH[OF smaller under])
    have current: "word ! i = word ! (i-p)"
      by (rule scan[OF _ less.prems]) (use False in arith)
    show ?thesis by (rule trans[OF current], rule trans[OF prev]) (simp only: residue)
  qed
qed

lemma even_open_period_scan_source:
  fixes word :: "nat list" and p :: nat
  assumes positive: "0 < p"
    and scan: "\<And>j. p \<le> j \<Longrightarrow> j < length word \<Longrightarrow> word ! j = word ! (j-p)"
  shows "word = even_open_indexed (\<lambda>i. word ! (i mod p)) (length word)"
proof (rule nth_equalityI)
  show "length word = length (even_open_indexed (\<lambda>i. word ! (i mod p)) (length word))" by simp
  fix i
  assume bound: "i < length word"
  show "word ! i = even_open_indexed (\<lambda>i. word ! (i mod p)) (length word) ! i"
    using even_open_period_scan_index[OF positive scan bound]
    by (simp only: even_open_indexed_nth[OF bound])
qed

theorem even_open_period_scan_guarded_response:
  fixes word :: "nat list" and p P t m q :: nat
  assumes period: "2 \<le> p" and within: "p \<le> length word"
    and scan: "\<And>j. p \<le> j \<Longrightarrow> j < length word \<Longrightarrow> word ! j = word ! (j-p)"
    and front: "even_open_triple m q 0 0 (word ! 0) = 0"
    and first: "even_open_triple m q 0 (word ! 0) (word ! 1) = word ! 0"
    and cells: "\<And>i. i < p \<Longrightarrow>
      even_open_triple m q (word ! i) (word ! (Suc i mod p))
        (word ! (Suc (Suc i) mod p)) = word ! (Suc i mod p)"
    and zero_guard: "t < P" and suffix_guard: "t < length word"
  shows "(even_open_windows m q ^^ t) (replicate P 0 @ word) =
      replicate (P-t) 0 @ take (length word-t) word"
    "length ((even_open_windows m q ^^ t) (replicate P 0 @ word)) = P+length word-2*t"
proof -
  let ?f = "\<lambda>i. word ! (i mod p)"
  have positive: "0 < p" using period by arith
  have source: "word = even_open_indexed ?f (length word)"
    by (rule even_open_period_scan_source[OF positive scan])
  have f0: "?f 0 = word ! 0" by simp
  have f1: "?f 1 = word ! 1" using period by simp
  have all_cells: "even_open_triple m q (?f i) (?f (Suc i)) (?f (Suc (Suc i))) = ?f (Suc i)" for i
  proof -
    have bound: "i mod p < p" by (rule mod_less_divisor[OF positive])
    note check = cells[OF bound]
    show ?thesis using check by (simp only: mod_Suc_eq mod_Suc_Suc_eq)
  qed
  have result: "(even_open_windows m q ^^ t) (replicate P 0 @ even_open_indexed ?f (length word)) =
      replicate (P-t) 0 @ even_open_indexed ?f (length word-t)"
    by (rule even_open_guarded_indexed_iterate[where f="?f" and L="length word" and m=m and q=q, OF _ _ all_cells zero_guard suffix_guard])
      (simp_all only: f0 f1 front first)
  have prefix: "take (length word-t) word = even_open_indexed ?f (length word-t)"
    using arg_cong[OF source, of "take (length word-t)"] by (simp add: even_open_indexed_take)
  show "(even_open_windows m q ^^ t) (replicate P 0 @ word) =
      replicate (P-t) 0 @ take (length word-t) word"
    by (subst prefix, subst (1) source, rule result)
  have width: "length ((even_open_windows m q ^^ t)
      (replicate P 0 @ even_open_indexed ?f (length word))) = P+length word-2*t"
    by (rule even_open_guarded_indexed_width[where f="?f" and L="length word" and m=m and q=q, OF _ _ all_cells zero_guard suffix_guard])
      (simp_all only: f0 f1 front first)
  show "length ((even_open_windows m q ^^ t) (replicate P 0 @ word)) = P+length word-2*t"
    by (subst (1) source, rule width)
qed

ML \<open>
 val checked = @{thms even_open_two_adjacent even_open_odd_tail
   even_open_right_exterior_independent even_open_zero_frontier_shape
   even_open_zero_frontier_small even_open_zero_frontier_multiple even_open_zero_frontier_certificate
   even_open_windows.simps even_open_indexed.simps even_open_indexed_length
   even_open_indexed_windows even_open_cyclic_windows even_open_alternating_indexed
   even_open_alternating.simps even_open_alternating_windows
   even_open_alternating_length even_open_alternating_boundary even_open_guarded_motif_step
   even_open_indexed_boundary even_open_guarded_indexed_step even_open_guarded_indexed_iterate
   even_open_guarded_indexed_width
   even_open_guarded_motif_iterate even_open_guarded_motif_width
   even_open_indexed_nth even_open_indexed_take even_open_stationary_source_response even_open_period_scan_index
   even_open_period_scan_source even_open_period_scan_guarded_response};
 val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";
 val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();
\<close>
end
