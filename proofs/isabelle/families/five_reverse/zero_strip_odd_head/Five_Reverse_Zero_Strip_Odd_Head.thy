theory Five_Reverse_Zero_Strip_Odd_Head
  imports Five_Reverse_Odd_Head_Width.Five_Reverse_Odd_Head_Width
begin

text \<open>The source owns the stripped tail, exposed digit and inlet.  The
interval covers every exposed digit and every inlet; it introduces neither a
chosen interior nor a repeated physical action.\<close>

lemma five_reblocked_reverse_pair:
  fixes t exposed :: nat
  assumes tail: "t < 100" and digit: "exposed < 10"
  shows "decimal_reverse_block3 (t + 100*exposed) =
    10 * ((t mod 10)*10 + t div 10) + exposed"
proof -
  have t10: "t div 10 < 10" using tail by (simp add: div_less_iff_less_mult)
  have factor10: "100*exposed = (10*exposed)*10" by (simp add: algebra_simps)
  have units: "(t + 100*exposed) mod 10 = t mod 10"
    unfolding factor10 by (rule mod_mult_self1)
  have tens: "(t + 100*exposed) div 10 = t div 10 + 10*exposed"
    unfolding factor10 using div_mult_self1[of 10 t "10*exposed"]
    by (simp add: add.commute)
  have hundreds: "(t + 100*exposed) div 100 = exposed"
    using div_mult_self2[of 100 t exposed] tail by simp
  show ?thesis
    by (simp only: decimal_reverse_block3_def units tens hundreds;
        simp add: digit t10 algebra_simps)
qed

theorem five_one_zero_odd_interval_general:
  fixes source n h pair prefix places :: nat
  assumes source: "source = 10*n" and positive: "0 < n"
    and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
    and pair: "pair = (source mod 1000) div 10"
    and prefix: "prefix = 5*((pair mod 10)*10 + pair div 10)"
    and interval: "10^places \<le> prefix" "prefix+4 < 10^(Suc places)"
    "prefix div 10^places = (prefix+4) div 10^places" "odd (prefix div 10^places)"
  shows "decimal_digit_count (five_reverse_step (five_reverse_step (five_reverse_step source))) =
    Suc (decimal_digit_count (five_reverse_step (five_reverse_step source)))"
proof -
  let ?exposed = "(source div 1000) mod 10"
  let ?inlet = "(5 * five_fixed_reverse h (n div 1000)) div 10^h"
  let ?y = "five_reverse_step source"
  have tail_bound: "source mod 1000 < 1000" by simp
  have pair_bound: "pair < 100"
    unfolding pair using tail_bound by (simp add: div_less_iff_less_mult)
  have exposed_bound: "?exposed < 10" by simp
  have reblock: "n mod 1000 = pair + 100*?exposed"
    using five_one_zero_reblock(3)[OF source positive normalized] by (simp only: pair)
  have block: "decimal_reverse_block3 (n mod 1000) =
      10 * ((pair mod 10)*10 + pair div 10) + ?exposed"
    unfolding reblock by (rule five_reblocked_reverse_pair[OF pair_bound exposed_bound])
  note physical = five_stripped_source_inlet[OF source positive normalized width clearance]
  have inlet_bound: "?inlet < 5" using physical(2) by simp
  have physical_prefix: "?y div 10^h =
      5 * decimal_reverse_block3 (n mod 1000) + ?inlet"
    using physical(3) by simp
  have small: "5*?exposed + ?inlet < 50"
    using exposed_bound inlet_bound by arith
  have carry: "(5*?exposed + ?inlet) div 10 < 5"
    using small by (simp add: div_less_iff_less_mult)
  have raw: "5 * decimal_reverse_block3 (n mod 1000) + ?inlet =
      prefix*10 + (5*?exposed + ?inlet)"
    using block prefix by (simp add: algebra_simps)
  have next_div: "?y div 10^(h+1) = (?y div 10^h) div 10"
    by (simp only: power_add power_one_right div_mult2_eq)
  have next_prefix: "?y div 10^(h+1) = prefix + (5*?exposed + ?inlet) div 10"
    using next_div physical_prefix raw by simp
  let ?digit = "prefix div 10^places"
  have low: "prefix \<le> ?y div 10^(h+1)" using next_prefix by simp
  have high: "?y div 10^(h+1) \<le> prefix+4" using next_prefix carry by arith
  have digit_low: "?digit \<le> (?y div 10^(h+1)) div 10^places"
    by (rule div_le_mono[OF low])
  have digit_high: "(?y div 10^(h+1)) div 10^places \<le> (prefix+4) div 10^places"
    by (rule div_le_mono[OF high])
  have top_div: "?y div 10^(h+1+places) = (?y div 10^(h+1)) div 10^places"
    proof -
    have factor: "(10::nat)^(h+1+places) = 10^(h+1)*10^places"
      by (simp add: power_add algebra_simps)
    show ?thesis by (simp only: factor div_mult2_eq)
  qed
  have top: "?y div 10^(h+1+places) = ?digit"
    using top_div digit_low digit_high interval(3) by arith
  have one: "1 \<le> ?digit" using div_le_mono[OF interval(1), of "10^places"] by simp
  have digit_positive: "0 < ?digit" using one by simp
  have prefix_limit: "prefix < 10^(Suc places)" using interval(2) by arith
  have digit_decimal: "?digit < 10" using prefix_limit
    by (simp add: div_less_iff_less_mult power_Suc mult.commute)
  have factor: "0 < (10::nat)^(h+1+places)" by simp
  have decomposition: "?y = ?digit * 10^(h+1+places) + ?y mod 10^(h+1+places)"
    using div_mult_mod_eq[of ?y "10^(h+1+places)"] top by (simp add: mult.commute)
  have remainder: "?y mod 10^(h+1+places) < 10^(h+1+places)" using factor by simp
  have lo: "?digit * 10^(h+1+places) \<le> ?y" using decomposition by simp
  have hi: "?y < (?digit+1) * 10^(h+1+places)"
    using decomposition remainder by (simp add: algebra_simps; arith)
  show ?thesis
    by (rule five_odd_head_next_growth(2)[OF digit_positive digit_decimal interval(4) lo hi])
qed


corollary five_one_zero_odd_interval_growth:
  fixes source n h pair prefix :: nat
  assumes source: "source = 10*n" and positive: "0 < n"
    and normalized: "n mod 10 \<noteq> 0"
    and width: "decimal_digit_count n = 3+h" and clearance: "4 \<le> h"
    and pair: "pair = (source mod 1000) div 10"
    and prefix: "prefix = 5*((pair mod 10)*10 + pair div 10)"
    and interval: "100 \<le> prefix" "prefix+4 < 1000"
      "prefix div 100 = (prefix+4) div 100" "odd (prefix div 100)"
  shows "decimal_digit_count (five_reverse_step (five_reverse_step (five_reverse_step source))) =
    Suc (decimal_digit_count (five_reverse_step (five_reverse_step source)))"
  by (rule five_one_zero_odd_interval_general[where places=2,
        OF source positive normalized width clearance pair prefix]) (use interval in simp_all)

lemma five_one_zero_odd_interval_source_control:
  "decimal_digit_count (five_reverse_step (five_reverse_step (five_reverse_step 2800503360))) =
    Suc (decimal_digit_count (five_reverse_step (five_reverse_step 2800503360)))"
  by (rule five_one_zero_odd_interval_growth[where n=280050336 and h=6 and pair=36 and prefix=315])
    (simp_all add: decimal_digit_count.simps)

lemma five_one_zero_two_digit_source_control:
  "decimal_digit_count (five_reverse_step (five_reverse_step (five_reverse_step 3165250410))) =
    Suc (decimal_digit_count (five_reverse_step (five_reverse_step 3165250410)))"
  by (rule five_one_zero_odd_interval_general[where n=316525041 and h=6 and pair=41 and prefix=70 and places=1])
    (simp_all add: decimal_digit_count.simps)

ML \<open>
  val checked = @{thms five_reblocked_reverse_pair five_one_zero_odd_interval_general
    five_one_zero_odd_interval_growth five_one_zero_odd_interval_source_control
    five_one_zero_two_digit_source_control};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted zero-strip odd-head source";
\<close>

end
