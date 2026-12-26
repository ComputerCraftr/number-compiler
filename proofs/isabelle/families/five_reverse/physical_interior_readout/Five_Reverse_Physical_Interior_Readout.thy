theory Five_Reverse_Physical_Interior_Readout
  imports Five_Reverse_Physical_Zero_Reissue.Five_Reverse_Physical_Zero_Reissue
    Five_Reverse.Five_Reverse_Point_Fringe
begin

text \<open>The physical source supplies the demanded interior digit and the
ordered carry entering its reflected product position. The two three-digit
faces do not determine either value. This is a single source-bound readout,
not an assertion of a repeated action or a closed SCC.\<close>

theorem five_normalized_interior_readout:
  fixes n high digit low a k :: nat
  assumes positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = Suc a+k"
    and split: "n = (10*high+digit)*10^k+low"
    and high: "high < 10^a" and digit: "digit < 10" and low: "low < 10^k"
    and separate: "3 \<le> a" "3 \<le> k"
  defines "carry \<equiv> (5*five_fixed_reverse a high) div 10^a"
  shows "(n div 10^k) mod 10 = digit"
    "carry < 5"
    "(five_reverse_step n div 10^a) mod 10 = (5*digit+carry) mod 10"
    "3 \<le> a \<and> 3 \<le> k"
proof -
  have quotient: "n div 10^k = 10*high+digit"
    unfolding split using low by simp
  show "(n div 10^k) mod 10 = digit"
    unfolding quotient using digit by simp
  have carry_bound: "carry < 5"
  proof -
    have high_bound: "five_fixed_reverse a high < 10^a"
      by (rule five_fixed_reverse_bound)
    have scaled: "5*five_fixed_reverse a high < 5*10^a"
      by (rule mult_strict_left_mono[OF high_bound]) simp
    show ?thesis unfolding carry_def using scaled by (simp add: div_less_iff_less_mult)
  qed
  show "carry < 5" by (rule carry_bound)
  have part: "five_fixed_reverse (Suc a) (10*high+digit) =
      digit*10^a+five_fixed_reverse a high"
    using five_fixed_reverse.simps(2)[of a "10*high+digit"] digit by simp
  have transported: "five_fixed_reverse (Suc a+k) n =
      five_fixed_reverse (Suc a+k) ((10*high+digit)*10^k+low)"
    by (rule arg_cong[OF split])
  have blocks: "five_fixed_reverse (Suc a+k) ((10*high+digit)*10^k+low) =
      10^(Suc a)*five_fixed_reverse k low + five_fixed_reverse (Suc a) (10*high+digit)"
    by (rule five_fixed_reverse_low_block[OF low])
  have reverse: "decimal_reverse n =
      10^(Suc a)*five_fixed_reverse k low + (digit*10^a+five_fixed_reverse a high)"
    using five_fixed_reverse_decimal[of n] width transported blocks part by simp
  have step: "five_reverse_step n =
      (10*(5*five_fixed_reverse k low) + 5*digit)*10^a + 5*five_fixed_reverse a high"
    unfolding five_reverse_step_def reverse by (simp only: power_Suc algebra_simps)
  have digit_value: "five_reverse_step n div 10^a =
      10*(5*five_fixed_reverse k low) + 5*digit + carry"
    unfolding step carry_def by simp
  show "(five_reverse_step n div 10^a) mod 10 = (5*digit+carry) mod 10"
    unfolding digit_value by (subst add.assoc, subst add.commute, rule mod_mult_self2)
  show "3 \<le> a \<and> 3 \<le> k" using separate by blast
qed

corollary five_zero_strip_interior_readout:
  fixes source n high digit low a k :: nat
  assumes source: "source = 10*n" and positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = Suc a+k"
    and split: "n = (10*high+digit)*10^k+low"
    and high: "high < 10^a" and digit: "digit < 10" and low: "low < 10^k"
    and separate: "3 \<le> a" "3 \<le> k"
  defines "carry \<equiv> (5*five_fixed_reverse a high) div 10^a"
  shows "(source div 10^(k+1)) mod 10 = digit"
    "carry < 5"
    "(five_reverse_step source div 10^a) mod 10 = (5*digit+carry) mod 10"
    "3 \<le> a \<and> 3 \<le> k"
proof -
  note interior = five_normalized_interior_readout[OF positive normalized width split high digit low separate]
  have source_quotient: "source div 10^(k+1) = n div 10^k"
    unfolding source by (simp add: power_add mult.commute)
  show "(source div 10^(k+1)) mod 10 = digit"
    using interior(1) source_quotient by simp
  show "carry < 5" using interior(2) unfolding carry_def by simp
  show "(five_reverse_step source div 10^a) mod 10 = (5*digit+carry) mod 10"
    using interior(3) five_one_zero_reblock(4)[OF source positive normalized]
    unfolding carry_def by simp
  show "3 \<le> a \<and> 3 \<le> k" using separate by blast
qed

text \<open>An arbitrary run of physical trailing zeroes is stripped before
reversal. The demanded source digit and its ordered carry are still issued
from the same normalized source; no future inlet or repeat action is assumed.\<close>

corollary five_trailing_zeroes_interior_readout:
  fixes source n high digit low a k z :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = Suc a+k"
    and split: "n = (10*high+digit)*10^k+low"
    and high: "high < 10^a" and digit: "digit < 10" and low: "low < 10^k"
    and separate: "3 \<le> a" "3 \<le> k"
  defines "carry \<equiv> (5*five_fixed_reverse a high) div 10^a"
  shows "(source div 10^(z+k)) mod 10 = digit"
    "carry < 5"
    "five_reverse_step source = five_reverse_step n"
    "(five_reverse_step source div 10^a) mod 10 = (5*digit+carry) mod 10"
    "decimal_digit_count source = Suc a+k+z"
    "3 \<le> a \<and> 3 \<le> k"
proof -
  note interior = five_normalized_interior_readout[OF positive normalized width split high digit low separate]
  have source_quotient: "source div 10^(z+k) = n div 10^k"
    unfolding source by (simp add: power_add mult.commute)
  have step: "five_reverse_step source = five_reverse_step n"
    unfolding source five_reverse_step_def
    using five_decimal_reverse_trailing_zeros[OF positive, of z] by simp
  have source_width: "decimal_digit_count source = decimal_digit_count n+z"
    using five_prefix_positive_high_width[where high=n and rest=0 and h=z, OF positive]
    by (simp add: source mult.commute)
  show "(source div 10^(z+k)) mod 10 = digit"
    using interior(1) source_quotient by simp
  show "carry < 5" using interior(2) unfolding carry_def by simp
  show "five_reverse_step source = five_reverse_step n" by (rule step)
  show "(five_reverse_step source div 10^a) mod 10 = (5*digit+carry) mod 10"
    using interior(3) step unfolding carry_def by simp
  show "decimal_digit_count source = Suc a+k+z" using source_width width by simp
  show "3 \<le> a \<and> 3 \<le> k" using separate by blast
qed

text \<open>Reissue is source-bound after an arbitrary zero strip. The next
inlet below is issued from the actual physical output; its bound does not
assert that an abbreviated face state determines its value or repeats.\<close>

theorem five_physical_zeroes_reissue_interior:
  fixes source n h z high digit low a k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
    and alignment: "3+h = Suc a+k"
    and split: "n = (10*high+digit)*10^k+low"
    and high: "high < 10^a" and digit: "digit < 10" and low: "low < 10^k"
    and separate: "3 \<le> a" "3 \<le> k"
  defines "inlet \<equiv> five_physical_ordered_inlet n h"
    and "growth \<equiv> if 2 \<le> n mod 10 then 1 else 0"
    and "carry \<equiv> (5*five_fixed_reverse a high) div 10^a"
  shows "inlet < 5"
    "decimal_digit_count source = 3+h+z"
    "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    "4 \<le> h \<and> 4 \<le> h+growth"
    "five_reverse_guarded_border_action (n div 10^h) (n mod 1000) inlet =
      Some ((five_reverse_step source div 10^(h+growth), five_reverse_step source mod 1000), growth)"
    "(source div 10^(z+k)) mod 10 = digit"
    "carry < 5"
    "(five_reverse_step source div 10^a) mod 10 = (5*digit+carry) mod 10"
    "five_physical_ordered_inlet (five_reverse_step source) (h+growth) < 5"
proof -
  note one = five_physical_zero_reissue[OF refl positive normalized width clearance]
  have width_interior: "decimal_digit_count n = Suc a+k" using width alignment by simp
  note interior = five_trailing_zeroes_interior_readout
    [OF source positive normalized width_interior split high digit low separate]
  have step: "five_reverse_step source = five_reverse_step n" using interior(3) .
  have target_width: "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    using one(5,7) step unfolding growth_def by simp
  show "inlet < 5" using one(2) unfolding inlet_def by simp
  show "decimal_digit_count source = 3+h+z" using interior(5) alignment by simp
  show "decimal_digit_count (five_reverse_step source) = 3+h+growth" by (rule target_width)
  show "4 \<le> h \<and> 4 \<le> h+growth" using clearance unfolding growth_def by simp
  show "five_reverse_guarded_border_action (n div 10^h) (n mod 1000) inlet =
      Some ((five_reverse_step source div 10^(h+growth), five_reverse_step source mod 1000), growth)"
    using one(1,5,11) step unfolding inlet_def growth_def by simp
  show "(source div 10^(z+k)) mod 10 = digit" by (rule interior(1))
  show "carry < 5" using interior(2) unfolding carry_def by simp
  show "(five_reverse_step source div 10^a) mod 10 = (5*digit+carry) mod 10"
    using interior(4) unfolding carry_def by simp
  have target_width': "decimal_digit_count (five_reverse_step source) = 3+(h+growth)"
    using target_width by (simp add: add.assoc)
  show "five_physical_ordered_inlet (five_reverse_step source) (h+growth) < 5"
    by (rule five_physical_two_face_inlet(1)[OF target_width'])
qed

lemma five_physical_inlet_fourth_digit:
  assumes positive: "0 < h"
  shows "five_physical_ordered_inlet source h = ((source div 1000) mod 10) div 2"
proof -
  obtain m where h: "h = Suc m" using positive by (cases h) auto
  let ?q = "source div 1000"
  let ?d = "?q mod 10"
  let ?r = "five_fixed_reverse m (?q div 10)"
  have digit: "?d < 10" by simp
  have bound: "?r < 10^m" by (rule five_fixed_reverse_bound)
  have scaled: "5*?r < 5*10^m" by (rule mult_strict_left_mono[OF bound]) simp
  have carry: "(5*?r) div 10^m < 5" using scaled by (simp add: div_less_iff_less_mult)
  have reverse: "five_fixed_reverse h ?q = ?d*10^m+?r"
    unfolding h by (simp only: five_fixed_reverse.simps)
  have quotient: "(5*five_fixed_reverse h ?q) div 10^m = 5*?d + (5*?r) div 10^m"
    unfolding reverse by (simp only: distrib_left mult.assoc[symmetric]; simp)
  have arithmetic: "(5*d+c) div 10 = d div 2" if "d < 10" "c < 5" for d c :: nat
    using that by presburger
  have halves: "(5*?d+(5*?r) div 10^m) div 10 = ?d div 2"
    by (rule arithmetic[OF digit carry])
  have scale: "(10::nat)^h = 10^m * 10" unfolding h by (rule power_Suc2)
  show ?thesis unfolding five_physical_ordered_inlet_def
    by (simp only: scale div_mult2_eq quotient halves)
qed

corollary five_physical_next_inlet_from_source_interior:
  fixes source n h z high digit low k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
    and alignment: "3+h = 4+k"
    and split: "n = (10*high+digit)*10^k+low"
    and high: "high < 10^3" and digit: "digit < 10" and low: "low < 10^k"
    and separate: "3 \<le> k"
  defines "carry \<equiv> (5*five_fixed_reverse 3 high) div 10^3"
    and "growth \<equiv> if 2 \<le> n mod 10 then 1 else 0"
  shows "five_physical_ordered_inlet (five_reverse_step source) (h+growth) =
    (((5*digit+carry) mod 10) div 2)"
proof -
  have w: "decimal_digit_count n = Suc 3+k" using width alignment by simp
  have readout: "(five_reverse_step source div 10^3) mod 10 = (5*digit+carry) mod 10"
    using five_trailing_zeroes_interior_readout(4)
      [where a=3, OF source positive normalized w split high digit low] separate
    unfolding carry_def by simp
  have pos: "0 < h+growth" using clearance by arith
  show ?thesis using five_physical_inlet_fourth_digit[OF pos, of "five_reverse_step source"] readout by simp
qed

text \<open>The fourth high output digit comes from the opposite physical
face. Growth keeps it in the existing three-digit low face and its issued
inlet; flat width exposes the next low-side digit and its interior carry.
These are single-step laws, not an assertion that the next demanded interior
is contained in any finite repeating state.\<close>

theorem five_physical_next_fourth_high:
  fixes source n h z high digit low :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
    and split: "n = (10*high+digit)*10^3+low"
    and high: "high < 10^(h-1)" and digit: "digit < 10" and low: "low < 10^3"
  defines "growth \<equiv> if 2 \<le> n mod 10 then 1 else 0"
    and "inlet \<equiv> five_physical_ordered_inlet n h"
    and "carry \<equiv> (5*five_fixed_reverse (h-1) high) div 10^(h-1)"
  shows "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    "(source div 10^(z+3)) mod 10 = digit"
    "carry < 5"
    "(five_reverse_step source div 10^(h+growth-1)) mod 10 =
      (if growth = 0 then (5*digit+carry) mod 10
       else (5*decimal_reverse_block3 (n mod 1000)+inlet) mod 10)"
proof -
  have inner_width: "decimal_digit_count n = Suc (h-1)+3"
    using width clearance by arith
  have separate: "3 \<le> h-1" using clearance by arith
  have three: "3 \<le> (3::nat)" by simp
  note inner = five_trailing_zeroes_interior_readout
    [where k=3, OF source positive normalized inner_width split high digit low separate three]
  have step: "five_reverse_step source = five_reverse_step n" by (rule inner(3))
  note one = five_physical_zero_reissue[OF refl positive normalized width clearance]
  show "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    using one(5,7) step unfolding growth_def by simp
  show "(source div 10^(z+3)) mod 10 = digit" by (rule inner(1))
  show "carry < 5" using inner(2) unfolding carry_def by simp
  have flat: "(five_reverse_step source div 10^(h-1)) mod 10 = (5*digit+carry) mod 10"
    using inner(4) unfolding carry_def .
  have grown: "(five_reverse_step source div 10^h) mod 10 =
      (5*decimal_reverse_block3 (n mod 1000)+inlet) mod 10"
    using five_physical_two_face_inlet(2)[OF width] step unfolding inlet_def by simp
  show "(five_reverse_step source div 10^(h+growth-1)) mod 10 =
      (if growth = 0 then (5*digit+carry) mod 10
       else (5*decimal_reverse_block3 (n mod 1000)+inlet) mod 10)"
    using flat grown unfolding growth_def by (cases "2 \<le> n mod 10") simp_all
qed

text \<open>The following continuation consumes an actual physical target and
its actual zero strip. Both ordered faces and the inlet are reissued from that
source. The four width effects include stripping as well as growth; they
summarize this admitted pair only and do not authorize a repeated action.\<close>

lemma five_continuation_prefix_guard_append:
  fixes balance :: int and xs ys :: "int list"
  assumes "prefix_guard id balance xs"
    "prefix_guard id (balance + fst (prefix_summary id xs)) ys"
  shows "prefix_guard id balance (xs @ ys)"
  using assms
  by (simp add: prefix_summary_guard_iff prefix_summary_append min_def; linarith)

theorem five_physical_stripped_continuation:
  fixes source n h z m h2 v high digit low k :: nat
  assumes source: "source = 10^z*n" and positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
    and target: "five_reverse_step source = 10^v*m"
    and target_positive: "0 < m" and target_normalized: "m mod 10 \<noteq> 0"
    and target_width: "decimal_digit_count m = 3+h2" and target_clearance: "4 \<le> h2"
    and alignment: "3+h = Suc (v+3)+k" and separate: "3 \<le> k"
    and split: "n = (10*high+digit)*10^k+low"
    and high: "high < 10^(v+3)" and digit: "digit < 10" and low: "low < 10^k"
  defines "growth \<equiv> if 2 \<le> n mod 10 then 1 else 0"
    and "growth2 \<equiv> if 2 \<le> m mod 10 then 1 else 0"
    and "carry \<equiv> (5*five_fixed_reverse (v+3) high) div 10^(v+3)"
    and "next_inlet \<equiv> five_physical_ordered_inlet m h2"
  shows "decimal_digit_count source = 3+h+z"
    "decimal_digit_count (five_reverse_step (five_reverse_step source)) = 3+h2+growth2"
    "h2+v = h+growth"
    "next_inlet = ((5*digit+carry) mod 10) div 2"
    "five_reverse_guarded_border_action (m div 10^h2) (m mod 1000) next_inlet =
      Some ((five_reverse_step (five_reverse_step source) div 10^(h2+growth2),
        five_reverse_step (five_reverse_step source) mod 1000), growth2)"
    "0 \<le> (int (h+z) - 4) + snd (prefix_summary id
      [- int z, int growth, - int v, int growth2])"
proof -
  have inner_width: "decimal_digit_count n = Suc (v+3)+k" using width alignment by simp
  have left: "3 \<le> v+3" by simp
  note inner = five_trailing_zeroes_interior_readout
    [OF source positive normalized inner_width split high digit low left separate]
  show "decimal_digit_count source = 3+h+z" using inner(5) alignment by simp
  note first = five_physical_zero_reissue[OF refl positive normalized width clearance]
  have middle_step: "five_reverse_step source = five_reverse_step n" by (rule inner(3))
  have middle_width: "decimal_digit_count (five_reverse_step source) = 3+h+growth"
    using first(5,7) middle_step unfolding growth_def by simp
  have strip_width: "decimal_digit_count (five_reverse_step source) = decimal_digit_count m+v"
    using five_prefix_positive_high_width[where high=m and rest=0 and h=v, OF target_positive]
    by (simp add: target mult.commute)
  have relation: "h2+v = h+growth" using middle_width strip_width target_width by arith
  show "h2+v = h+growth" by (rule relation)
  have middle_quotient: "five_reverse_step source div 10^(v+3) = m div 1000"
    unfolding target by (simp add: power_add mult.commute)
  have target_digit: "(m div 1000) mod 10 = (5*digit+carry) mod 10"
    using inner(4) middle_quotient unfolding carry_def by simp
  have h2positive: "0 < h2" using target_clearance by arith
  show "next_inlet = ((5*digit+carry) mod 10) div 2"
    using five_physical_inlet_fourth_digit[OF h2positive, of m] target_digit
    unfolding next_inlet_def by simp
  have target_step: "five_reverse_step (five_reverse_step source) = five_reverse_step (10^v*m)"
    by (rule arg_cong[OF target, where f=five_reverse_step])
  have stripped_step: "five_reverse_step (10^v*m) = five_reverse_step m"
    by (simp only: five_reverse_step_def five_decimal_reverse_trailing_zeros[OF target_positive, of v])
  have second_step: "five_reverse_step (five_reverse_step source) = five_reverse_step m"
    by (rule trans[OF target_step stripped_step])
  note second = five_physical_zero_reissue[OF refl target_positive target_normalized
    target_width target_clearance]
  show "decimal_digit_count (five_reverse_step (five_reverse_step source)) = 3+h2+growth2"
    using second(5,7) second_step unfolding growth2_def by simp
  show "five_reverse_guarded_border_action (m div 10^h2) (m mod 1000) next_inlet =
      Some ((five_reverse_step (five_reverse_step source) div 10^(h2+growth2),
        five_reverse_step (five_reverse_step source) mod 1000), growth2)"
    using second(1,5,11) second_step unfolding next_inlet_def growth2_def by simp
  have relation_int: "int h2 + int v = int h + int growth"
    using arg_cong[OF relation, where f="\<lambda>x::nat. int x"] by simp
  have empty: "prefix_guard id b [] \<longleftrightarrow> 0 \<le> b" for b :: int
    by (simp add: prefix_guard_def)
  have first_clear: "(4::int) \<le> int h" using clearance by simp
  have second_clear: "(4::int) \<le> int h2" using target_clearance by simp
  have nonnegative: "0 \<le> int z" "0 \<le> int growth" "0 \<le> int v" "0 \<le> int growth2"
    by simp_all
  have guard: "prefix_guard id (int (h+z) - 4) [- int z, int growth, - int v, int growth2]"
    using first_clear second_clear relation_int nonnegative
    by (simp only: prefix_guard_cons empty id_apply of_nat_add; intro conjI; linarith)
  show "0 \<le> (int (h+z) - 4) + snd (prefix_summary id
      [- int z, int growth, - int v, int growth2])"
    using guard by (simp only: prefix_summary_guard_iff)
qed

text \<open>The horizon guard is a finite source-issued clearance claim.
It makes no periodicity or powered-action assertion: each ordered inlet is
read from the actual source at the requested physical tick.\<close>

lemma five_product_single_zero:
  fixes r :: nat
  assumes "r mod 10 \<noteq> 0"
  shows "(5*r) mod 10 \<noteq> 0 \<or> ((5*r) div 10) mod 10 \<noteq> 0"
  using assms by presburger

lemma five_strip_from_suffix:
  fixes y :: nat
  assumes suffix: "y mod 10 \<noteq> 0 \<or> (y div 10) mod 10 \<noteq> 0"
  obtains m z where "y = 10^z*m" "z \<le> 1" "0 < m" "m mod 10 \<noteq> 0"
proof (cases "y mod 10 = 0")
  case True
  have norm: "(y div 10) mod 10 \<noteq> 0" using suffix True by simp
  have pos: "0 < y div 10" using norm by presburger
  have eq: "y = 10^1*(y div 10)" using div_mult_mod_eq[of y 10] True by (simp add: mult.commute)
  show thesis by (rule that[OF eq order_refl pos norm])
next
  case False
  have pos: "0 < y" using False by presburger
  show thesis by (rule that[where z=0 and m=y]) (use pos False in simp_all)
qed

theorem five_normalized_successor_strip:
  fixes n h :: nat
  assumes positive: "0 < n" and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
  obtains m z h2 where
    "five_reverse_step n = 10^z*m" "z \<le> 1" "0 < m" "m mod 10 \<noteq> 0"
    "decimal_digit_count m = 3+h2" "h \<le> Suc h2"
proof -
  let ?y = "five_reverse_step n"
  have units: "decimal_reverse n mod 10 \<noteq> 0"
    by (rule five_decimal_reverse_units_nonzero[OF positive])
  have suffix: "?y mod 10 \<noteq> 0 \<or> (?y div 10) mod 10 \<noteq> 0"
    using five_product_single_zero[OF units] by (simp only: five_reverse_step_def)
  obtain m z where factor: "?y = 10^z*m" and zbound: "z \<le> 1"
    and mpos: "0 < m" and mnorm: "m mod 10 \<noteq> 0"
    by (rule five_strip_from_suffix[OF suffix])
  have next_width: "decimal_digit_count ?y =
      3+h+(if 2 \<le> n mod 10 then 1 else 0)"
    using five_physical_first_width_from_stripped_source
      [where source=n and n=n and z=0 and k="2+h", OF _ positive normalized]
      width by simp
  have strip_width: "decimal_digit_count ?y = decimal_digit_count m+z"
  proof -
    have eq: "?y = m * 10^z + 0" using factor by (metis mult.commute add_0_right)
    have count: "decimal_digit_count (m * 10^z + 0) = decimal_digit_count m+z"
      by (rule five_prefix_positive_high_width[OF mpos]) simp
    show ?thesis by (rule trans[OF arg_cong[OF eq, where f=decimal_digit_count] count])
  qed
  let ?h2 = "decimal_digit_count m-3"
  have mwidth: "decimal_digit_count m = 3+?h2"
    using next_width strip_width zbound clearance by (cases "2 \<le> n mod 10"; simp_all; arith)
  have loss: "h \<le> Suc ?h2"
    using next_width strip_width zbound mwidth by (cases "2 \<le> n mod 10"; simp_all; arith)
  show thesis by (rule that[OF factor zbound mpos mnorm mwidth loss])
qed

definition five_physical_horizon_guard :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "five_physical_horizon_guard source remaining \<longleftrightarrow>
    (\<exists>n z h. source = 10^z*n \<and> 0 < n \<and> n mod 10 \<noteq> 0 \<and>
      decimal_digit_count n = 3+h \<and> 4+remaining \<le> h)"

lemma five_physical_horizon_guard_nonempty:
  "\<exists>source. five_physical_horizon_guard source horizon"
proof -
  let ?p = "(10::nat)^(6+horizon)"
  let ?source = "?p+1"
  have power: "0 < ?p" by simp
  have lower: "?p \<le> ?source" by simp
  have upper: "?source < 10^(Suc (6+horizon))"
    using power by (simp only: power_Suc; arith)
  have width: "decimal_digit_count ?source = 3+(4+horizon)"
    using five_decimal_count_between_powers[OF lower upper] by simp
  have multiple: "?p = 10 * (10::nat)^(5+horizon)" by (simp add: power_add)
  have normalized: "?source mod 10 \<noteq> 0"
    by (subst multiple) presburger
  show ?thesis unfolding five_physical_horizon_guard_def
    by (rule exI[of _ ?source], rule exI[of _ ?source], rule exI[of _ 0], rule exI[of _ "4+horizon"])
      (use width normalized in simp)
qed

lemma five_physical_horizon_guard_step:
  assumes "five_physical_horizon_guard source (Suc remaining)"
  shows "five_physical_horizon_guard (five_reverse_step source) remaining"
proof -
  obtain n z h where source: "source = 10^z*n" and positive: "0 < n"
    and normalized: "n mod 10 \<noteq> 0" and width: "decimal_digit_count n = 3+h"
    and enough: "4+Suc remaining \<le> h"
    using assms unfolding five_physical_horizon_guard_def by blast
  have clearance: "4 \<le> h" using enough by arith
  obtain m v h2 where target: "five_reverse_step n = 10^v*m"
    and mpos: "0 < m" and mnorm: "m mod 10 \<noteq> 0"
    and mwidth: "decimal_digit_count m = 3+h2" and loss: "h \<le> Suc h2"
    using five_normalized_successor_strip[OF positive normalized width clearance] by blast
  have step: "five_reverse_step source = five_reverse_step n"
    unfolding source five_reverse_step_def
    by (simp only: five_decimal_reverse_trailing_zeros[OF positive, of z])
  have bound: "4+remaining \<le> h2" using enough loss by arith
  have eq: "five_reverse_step source = 10^v*m" by (rule trans[OF step target])
  show ?thesis unfolding five_physical_horizon_guard_def
    by (rule exI[of _ m], rule exI[of _ v], rule exI[of _ h2])
      (intro conjI eq mpos mnorm mwidth bound)
qed

lemma five_physical_horizon_orbit:
  assumes guard: "five_physical_horizon_guard seed horizon" and bound: "i \<le> horizon"
  shows "five_physical_horizon_guard (five_reverse_orbit i seed) (horizon-i)"
  using bound
proof (induction i)
  case 0
  then show ?case using guard by simp
next
  case (Suc i)
  have ibound: "i \<le> horizon" using Suc.prems by simp
  have previous: "five_physical_horizon_guard (five_reverse_orbit i seed) (horizon-i)"
    by (rule Suc.IH[OF ibound])
  have remaining: "horizon-i = Suc (horizon-Suc i)" using Suc.prems by arith
  have "five_physical_horizon_guard (five_reverse_step (five_reverse_orbit i seed)) (horizon-Suc i)"
    by (rule five_physical_horizon_guard_step) (use previous remaining in simp)
  then show ?case by simp
qed

theorem five_physical_horizon_issued_action:
  assumes guard: "five_physical_horizon_guard seed horizon" and bound: "i \<le> horizon"
  obtains n z h where
    "five_reverse_orbit i seed = 10^z*n" "0 < n" "n mod 10 \<noteq> 0"
    "decimal_digit_count n = 3+h" "4+(horizon-i) \<le> h"
    "five_physical_ordered_inlet n h < 5"
    "five_reverse_guarded_border_action (n div 10^h) (n mod 1000)
      (five_physical_ordered_inlet n h) =
      Some ((five_reverse_orbit (Suc i) seed div 10^(h+(if 2 \<le> n mod 10 then 1 else 0)),
        five_reverse_orbit (Suc i) seed mod 1000), (if 2 \<le> n mod 10 then 1 else 0))"
proof -
  let ?source = "five_reverse_orbit i seed"
  obtain n z h where source: "?source = 10^z*n" and positive: "0 < n"
    and normalized: "n mod 10 \<noteq> 0" and width: "decimal_digit_count n = 3+h"
    and enough: "4+(horizon-i) \<le> h"
    using five_physical_horizon_orbit[OF guard bound]
    unfolding five_physical_horizon_guard_def by blast
  have clearance: "4 \<le> h" using enough by arith
  let ?growth = "if 2 \<le> n mod 10 then 1 else 0"
  let ?inlet = "five_physical_ordered_inlet n h"
  have step: "five_reverse_step ?source = five_reverse_step n"
    unfolding source five_reverse_step_def
    by (simp only: five_decimal_reverse_trailing_zeros[OF positive, of z])
  note one = five_physical_zero_reissue[OF refl positive normalized width clearance]
  have issued: "?inlet < 5" using one(2) by simp
  have action: "five_reverse_guarded_border_action (n div 10^h) (n mod 1000) ?inlet =
      Some ((five_reverse_orbit (Suc i) seed div 10^(h+?growth),
        five_reverse_orbit (Suc i) seed mod 1000), ?growth)"
    using one(1,5,11) step by simp
  show thesis by (rule that[OF source positive normalized width enough issued action])
qed

text \<open>These controls have the same normalized faces, width and phase,
but their source-issued next inlets differ. They do not define a table or
claim that a finite chart determines its unobserved interior.\<close>
lemma five_interior_distinguishing_controls:
  "(316091041::nat) div 10^6 = 316" "(316100041::nat) div 10^6 = 316"
  "(316091041::nat) mod 1000 = 41" "(316100041::nat) mod 1000 = 41"
  "(316091041::nat) mod 45 = 16" "(316100041::nat) mod 45 = 16"
  "five_physical_ordered_inlet 316091041 6 = 0"
  "five_physical_ordered_inlet 316100041 6 = 0"
  "five_reverse_step 316091041 = 700953065"
  "five_reverse_step 316100041 = 700008065"
  "(316091041::nat) div 10^3 mod 10 = 1"
  "(316100041::nat) div 10^3 mod 10 = 0"
  "(700953065::nat) div 10^5 mod 10 = 9"
  "(700008065::nat) div 10^5 mod 10 = 0"
  "(700953065::nat) div 10^6 = 700" "(700008065::nat) div 10^6 = 700"
  "(700953065::nat) mod 1000 = 65" "(700008065::nat) mod 1000 = 65"
  "(700953065::nat) mod 45 = 35" "(700008065::nat) mod 45 = 35"
  "five_physical_ordered_inlet 700953065 6 = 1"
  "five_physical_ordered_inlet 700008065 6 = 4"
proof -
  have r1: "five_fixed_reverse 6 316091 = 190613"
    by (subst five_fixed_reverse_at_width) (simp_all add: decimal_digit_count.simps decimal_reverse.simps)
  have r2: "five_fixed_reverse 6 316100 = 1613"
    by (subst five_fixed_reverse_at_width) (simp_all add: decimal_digit_count.simps decimal_reverse.simps)
  have r3: "five_fixed_reverse 6 700953 = 359007"
    by (subst five_fixed_reverse_at_width) (simp_all add: decimal_digit_count.simps decimal_reverse.simps)
  have r4: "five_fixed_reverse 6 700008 = 800007"
    by (subst five_fixed_reverse_at_width) (simp_all add: decimal_digit_count.simps decimal_reverse.simps)
  show "(316091041::nat) div 10^6 = 316" "(316100041::nat) div 10^6 = 316"
    "(316091041::nat) mod 1000 = 41" "(316100041::nat) mod 1000 = 41"
    "(316091041::nat) mod 45 = 16" "(316100041::nat) mod 45 = 16"
    "five_physical_ordered_inlet 316091041 6 = 0"
    "five_physical_ordered_inlet 316100041 6 = 0"
    "five_reverse_step 316091041 = 700953065"
    "five_reverse_step 316100041 = 700008065"
    "(316091041::nat) div 10^3 mod 10 = 1"
    "(316100041::nat) div 10^3 mod 10 = 0"
    "(700953065::nat) div 10^5 mod 10 = 9"
    "(700008065::nat) div 10^5 mod 10 = 0"
    "(700953065::nat) div 10^6 = 700" "(700008065::nat) div 10^6 = 700"
    "(700953065::nat) mod 1000 = 65" "(700008065::nat) mod 1000 = 65"
    "(700953065::nat) mod 45 = 35" "(700008065::nat) mod 45 = 35"
    "five_physical_ordered_inlet 700953065 6 = 1"
    "five_physical_ordered_inlet 700008065 6 = 4"
    by (simp_all add: five_physical_ordered_inlet_def r1 r2 r3 r4
        five_reverse_step_def decimal_reverse.simps decimal_digit_count.simps)
qed

lemma five_normalized_interior_control_transport:
  "(five_reverse_step 316091041 div 10^5) mod 10 = 9"
  "(five_reverse_step 316100041 div 10^5) mod 10 = 0"
proof -
  have reverse1: "five_fixed_reverse 5 31609 = 90613"
    by (subst five_fixed_reverse_at_width) (simp_all add: decimal_digit_count.simps decimal_reverse.simps)
  have reverse2: "five_fixed_reverse 5 31610 = 1613"
    by (subst five_fixed_reverse_at_width) (simp_all add: decimal_digit_count.simps decimal_reverse.simps)
  have one: "(five_reverse_step 316091041 div 10^5) mod 10 =
      (5*1+(5*five_fixed_reverse 5 31609) div 10^5) mod 10"
    by (rule five_normalized_interior_readout(3)[where n=316091041 and high=31609
        and digit=1 and low=41 and a=5 and k=3])
      (simp_all add: decimal_digit_count.simps)
  have two: "(five_reverse_step 316100041 div 10^5) mod 10 =
      (5*0+(5*five_fixed_reverse 5 31610) div 10^5) mod 10"
    by (rule five_normalized_interior_readout(3)[where n=316100041 and high=31610
        and digit=0 and low=41 and a=5 and k=3])
      (simp_all add: decimal_digit_count.simps)
  show "(five_reverse_step 316091041 div 10^5) mod 10 = 9"
    using one reverse1 by simp
  show "(five_reverse_step 316100041 div 10^5) mod 10 = 0"
    using two reverse2 by simp
qed

text \<open>Raw coordinates retain the actual accumulated low trim. The
following endpoint bounds concern the physical stencil; a moving wake is
still required to be issued by the source, rather than inferred here.\<close>

definition five_clearance_step :: "(int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "five_clearance_step f x = five_point_stencil (f (x-2)) (f (x-1)) (f x)"

lemma five_clearance_physical_step:
  assumes dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and trim: "t = five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "fringe_cell (five_point_two_word w) (x - int (origin+t)) =
    five_clearance_step (\<lambda>j. fringe_cell w (j - int origin)) x"
  using fringe_two_word[OF dec border trim, of "x - int (origin+t)"]
  by (simp add: five_clearance_step_def algebra_simps)

lemma five_clearance_high_birth:
  "five_point_stencil d 0 0 = 2*(d mod 2)"
  by (simp add: five_point_stencil_def mod2_eq_if split: if_splits)

lemma five_clearance_high_alive:
  assumes pos: "0 < d"
  shows "five_point_stencil a b d \<noteq> 0 \<or>
    five_point_stencil b d 0 \<noteq> 0 \<or> five_point_stencil d 0 0 \<noteq> 0"
proof (cases "even d")
  case False
  then show ?thesis by (simp add: five_clearance_high_birth odd_iff_mod_2_eq_one)
next
  case True
  obtain k where dk: "d = 2*k" using True by (elim evenE)
  show ?thesis
  proof (cases "2 \<le> 5 * (b mod 2) + k")
    case True
    then have "0 < (5 * (b mod 2) + k) div 2" by arith
    then have "five_point_stencil b d 0 \<noteq> 0"
      by (simp add: five_point_stencil_def dk)
    then show ?thesis by blast
  next
    case False
    have "k = 1" "b mod 2 = 0" using False pos dk by arith+
    then show ?thesis by (simp add: five_point_stencil_def dk)
  qed
qed

lemma five_clearance_step_tail:
  assumes tail: "\<And>x. J < x \<Longrightarrow> f x = 0" and x: "J+2 < x"
  shows "five_clearance_step f x = 0"
proof -
  have "f (x-2)=0" "f (x-1)=0" "f x=0" using tail x by auto
  then show ?thesis by (simp add: five_clearance_step_def five_point_stencil_def)
qed

lemma five_clearance_step_nonretreat:
  assumes last: "f J \<noteq> 0"
    and tail: "\<And>x. J < x \<Longrightarrow> f x = 0"
  shows "\<exists>x\<ge>J. five_clearance_step f x \<noteq> 0"
proof -
  have alive: "five_point_stencil (f (J-2)) (f (J-1)) (f J) \<noteq> 0 \<or>
      five_point_stencil (f (J-1)) (f J) 0 \<noteq> 0 \<or>
      five_point_stencil (f J) 0 0 \<noteq> 0"
    by (rule five_clearance_high_alive) (use last in simp)
  have zero: "f (1+J)=0" "f (J+1)=0" "f (J+2)=0" using tail by auto
  consider "five_point_stencil (f (J-2)) (f (J-1)) (f J) \<noteq> 0"
    | "five_point_stencil (f (J-1)) (f J) 0 \<noteq> 0"
    | "five_point_stencil (f J) 0 0 \<noteq> 0" using alive by blast
  then show ?thesis
  proof cases
    case 1 then show ?thesis by (intro exI[of _ J]) (simp add: five_clearance_step_def)
  next
    case 2 then show ?thesis using zero
      by (intro exI[of _ "J+1"]) (simp add: five_clearance_step_def)
  next
    case 3 then show ?thesis using zero
      by (intro exI[of _ "J+2"]) (simp add: five_clearance_step_def)
  qed
qed

lemma five_clearance_two_step_tail:
  assumes tail: "\<And>x. J < x \<Longrightarrow> f x = 0" and x: "J+3 < x"
  shows "five_clearance_step (five_clearance_step f) x = 0"
proof -
  let ?g = "five_clearance_step f"
  have high: "?g (J+2) = 2*(f J mod 2)"
    using tail[of "1+J"] tail[of "J+2"]
    by (simp add: five_clearance_step_def five_clearance_high_birth)
  have later: "\<And>y. J+2 < y \<Longrightarrow> ?g y = 0"
    by (rule five_clearance_step_tail[OF tail])
  show ?thesis
  proof (cases "x = J+4")
    case True
    have at: "five_clearance_step ?g x =
        five_point_stencil (?g (J+2)) (?g (J+3)) (?g (J+4))"
      unfolding five_clearance_step_def using True by (simp add: algebra_simps)
    have zeros: "?g (J+3) = 0" "?g (J+4) = 0" by (rule later, simp)+
    show ?thesis by (simp only: at high zeros five_clearance_high_birth) simp
  next
    case False
    have far: "J+2+2 < x" using x False by arith
    show ?thesis by (rule five_clearance_step_tail[where f="?g" and J="J+2" and x=x, OF later far])
  qed
qed

lemma five_clearance_all_phases_lower:
  fixes J :: "nat \<Rightarrow> int" and B0 :: int
  assumes monotone: "\<And>t. t < N \<Longrightarrow> J t \<le> J (Suc t)"
    and bound: "t \<le> N"
  shows "J 0 - B0 - 2*int t \<le> J t - (B0 + 2*int t)"
proof -
  have "J 0 \<le> J t" using bound
  proof (induction t)
    case 0 then show ?case by simp
  next
    case (Suc t)
    have "t < N" using Suc.prems by simp
    then show ?case using Suc.IH Suc.prems monotone[of t] by auto
  qed
  then show ?thesis by simp
qed

lemma five_clearance_pair_upper:
  fixes J :: "nat \<Rightarrow> int" and B0 :: int
  assumes pair: "\<And>t. t+2 \<le> N \<Longrightarrow> J (t+2) \<le> J t+3"
    and bound: "2*k \<le> N"
  shows "J (2*k) - (B0+2*int (2*k)) \<le> J 0-B0-int k"
proof -
  have "J (2*k) \<le> J 0+3*int k" using bound
  proof (induction k)
    case 0 then show ?case by simp
  next
    case (Suc k)
    have b: "2*k+2 \<le> N" using Suc.prems by simp
    have prev: "2*k \<le> N" using b by arith
    have step: "J (2*k+2) \<le> J (2*k)+3" by (rule pair[OF b])
    show ?case using Suc.IH[OF prev] step by simp
  qed
  then show ?thesis by simp
qed

text \<open>The endpoint is the last occupied column in the untrimmed
coordinates. Its bounds follow from the step equation and support alone.
The moving cut below is meaningful while the source issues that motion.\<close>

theorem five_clearance_run:
  fixes F :: "nat \<Rightarrow> int \<Rightarrow> nat" and J :: "nat \<Rightarrow> int"
    and B :: int
  assumes step: "\<And>i. i < N \<Longrightarrow> F (Suc i) = five_clearance_step (F i)"
    and live: "\<And>i. i \<le> N \<Longrightarrow> F i (J i) \<noteq> 0"
    and tail: "\<And>i x. i \<le> N \<Longrightarrow> J i < x \<Longrightarrow> F i x = 0"
    and t: "t \<le> N"
  shows "J 0 - B - 2*int t \<le> J t - (B + 2*int t)"
    and "J t - (B + 2*int t) \<le> J 0 - B - int (t div 2)"
proof -
  have one: "J i \<le> J (Suc i) \<and> J (Suc i) \<le> J i + 2" if h: "i < N" for i
  proof -
    have le: "i \<le> N" and su: "Suc i \<le> N" using h by simp_all
    obtain y where y: "J i \<le> y" "five_clearance_step (F i) y \<noteq> 0"
      using five_clearance_step_nonretreat[where f="F i" and J="J i", OF live[OF le] tail[OF le]] by blast
    have "y \<le> J (Suc i)" using y(2) tail[OF su, of y] step[OF h] by force
    moreover have "J (Suc i) \<le> J i + 2"
      using live[OF su] five_clearance_step_tail[where f="F i" and J="J i", OF tail[OF le], of "J (Suc i)"]
      by (force simp only: step[OF h] not_le)
    ultimately show ?thesis using y(1) by arith
  qed
  show "J 0 - B - 2*int t \<le> J t - (B + 2*int t)"
    by (rule five_clearance_all_phases_lower[OF _ t]) (use one in blast)
  have pair: "J (i+2) \<le> J i+3" if h: "i+2 \<le> N" for i
  proof -
    have le: "i \<le> N" and lt: "i < N" and su: "Suc i < N" using h by arith+
    have pair_step: "F (i+2) = five_clearance_step (five_clearance_step (F i))"
      using step[OF su] step[OF lt] by simp
    show ?thesis using live[OF h] five_clearance_two_step_tail[where f="F i" and J="J i", OF tail[OF le], of "J (i+2)"]
      by (force simp only: pair_step not_le)
  qed
  let ?k = "t div 2"
  have even_le: "2*?k \<le> N" using t by arith
  have upper: "J (2*?k) - (B+2*int (2*?k)) \<le> J 0-B-int ?k"
    by (rule five_clearance_pair_upper[where J=J and N=N and k="?k", OF pair even_le])
  show "J t - (B + 2*int t) \<le> J 0 - B - int (t div 2)"
  proof (cases "t = 2*?k")
    case True then show ?thesis using upper by metis
  next
    case False
    have odd: "t = Suc (2*?k)" using False by arith
    have lt: "2*?k < N" using odd t by arith
    have a: "J t \<le> J (2*?k) + 2" using one[OF lt] odd by metis
    have b: "int t = int (2*?k) + 1" using arg_cong[OF odd, of int] by simp
    show ?thesis using upper a b by linarith
  qed
qed

ML \<open>
  val checked = @{thms five_normalized_interior_readout five_zero_strip_interior_readout
    five_trailing_zeroes_interior_readout five_physical_zeroes_reissue_interior
    five_physical_inlet_fourth_digit five_physical_next_inlet_from_source_interior
    five_physical_next_fourth_high five_continuation_prefix_guard_append
    five_physical_stripped_continuation five_product_single_zero five_normalized_successor_strip
    five_physical_horizon_guard_nonempty five_physical_horizon_guard_step
    five_physical_horizon_orbit
    five_physical_horizon_issued_action
    five_interior_distinguishing_controls five_normalized_interior_control_transport
    five_clearance_physical_step five_clearance_high_birth five_clearance_high_alive
    five_clearance_step_tail five_clearance_step_nonretreat five_clearance_two_step_tail
    five_clearance_all_phases_lower five_clearance_pair_upper five_clearance_run};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted physical interior readout";
\<close>
end
