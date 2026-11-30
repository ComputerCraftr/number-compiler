theory Collatz_Centered_Carry_Signal
  imports Collatz_Edge_Digit_Cycle_Refinement "HOL-Number_Theory.Residues"
    "HOL.Bit_Operations"
begin

unbundle bit_operations_syntax

text \<open>For a receiving source with exact dyadic headroom h, the scaled
physical endpoint has correction -2^t. At every admitted tick t, adding
its lower bits increments the multiplication carry precisely at the cuts
above h. The emitted numerator uses the moving correction.\<close>

lemma collatz_centered_cut_below_headroom:
  fixes center h cut gain tick :: nat
  assumes "2^h dvd center" "cut \<le> h"
  shows "center mod 2^cut = 0"
    and "(gain * (center mod 2^cut)) div 2^cut = 0"
    and "(gain * (center mod 2^cut) + (2^cut - 2^tick)) div 2^cut = 0"
proof -
  have "2^cut dvd center"
    by (rule dvd_trans[OF dvd_power_le[OF dvd_refl assms(2)] assms(1)])
  then have zero: "center mod 2^cut = 0" by simp
  show "center mod 2^cut = 0" by (rule zero)
  show "(gain * (center mod 2^cut)) div 2^cut = 0" using zero by simp
  have "(2::nat)^cut - 2^tick < 2^cut" by simp
  then show "(gain * (center mod 2^cut) + (2^cut - 2^tick)) div 2^cut = 0"
    using zero by simp
qed

theorem collatz_centered_carry_correction:
  fixes center gain h cut tick :: nat
  assumes headroom: "2^h dvd center" "\<not> 2^(Suc h) dvd center"
    and tick: "tick \<le> h"
    and unit: "odd gain"
  shows "(gain * (center mod 2^cut) + (2^cut - 2^tick)) div 2^cut =
    (gain * (center mod 2^cut)) div 2^cut + (if h < cut then 1 else 0)"
proof (cases "h < cut")
  case False
  have order: "cut \<le> h" using False by simp
  have "2^cut dvd center"
    by (rule dvd_trans[OF dvd_power_le[OF dvd_refl order] headroom(1)])
  then have zero: "center mod 2^cut = 0" by simp
  have "2^cut - (2::nat)^tick < 2^cut" by simp
  then show ?thesis using False zero by simp
next
  case True
  let ?m = "(2::nat)^cut"
  let ?a = "gain * (center mod ?m)"
  let ?r = "?a mod ?m"
  let ?b = "?m - (2::nat)^tick"
  have h_div: "2^h dvd ?m"
    by (rule dvd_power_le[OF dvd_refl]) (use True in simp)
  have next_div: "2^(Suc h) dvd ?m"
    by (rule dvd_power_le[OF dvd_refl]) (use True in simp)
  have center_low: "2^h dvd center mod ?m"
    by (rule dvd_mod[OF headroom(1) h_div])
  have carry_low: "2^h dvd ?r"
    by (rule dvd_mod[OF _ h_div]) (use center_low in simp)
  have "coprime (2::nat) gain" using unit by simp
  then have unit_power: "coprime (2^(Suc h)) gain" by simp
  have r_nonzero: "?r \<noteq> 0"
  proof
    assume zero: "?r = 0"
    have "?m dvd ?a" by (rule dvd_eq_mod_eq_0[THEN iffD2, OF zero])
    then have "2^(Suc h) dvd ?a" by (rule dvd_trans[OF next_div])
    then have "2^(Suc h) dvd center mod ?m"
      using coprime_dvd_mult_left_iff[OF unit_power, of "center mod ?m"]
      by (simp add: mult.commute)
    then show False using headroom(2) dvd_mod_iff[OF next_div, of center] by blast
  qed
  have lower: "(2::nat)^tick \<le> ?r"
    by (rule order_trans[OF power_increasing[OF tick] dvd_imp_le[OF carry_low]])
       (use r_nonzero in simp_all)
  have bias: "?b < ?m" by simp
  have r_upper: "?r < ?m" by simp
  have tick_power: "(2::nat)^tick \<le> ?m"
    using tick True by (intro power_increasing) simp_all
  have span: "?m \<le> ?r + ?b" using lower tick_power by arith
  have small: "?r + ?b < 2 * ?m" using r_upper bias by arith
  have below: "(?r + ?b) div ?m < 2"
    using small by (simp add: div_less_iff_less_mult mult.commute)
  have positive_modulus: "0 < ?m" by simp
  have reaches: "(?r + ?b) div ?m < 1 \<longleftrightarrow> ?r + ?b < 1 * ?m"
    by (rule div_less_iff_less_mult[OF positive_modulus])
  have above: "\<not> (?r + ?b) div ?m < 1"
    using reaches span by (simp only: mult_1_left not_less)
  have carry_one: "(?r + ?b) div ?m = 1" using above below by arith
  have "(?a + ?b) div ?m = ?a div ?m + ?b div ?m +
      ((?a mod ?m + ?b mod ?m) div ?m)"
    by (rule div_add1_eq)
  also have "\<dots> = ?a div ?m + 1" using bias carry_one by simp
  finally show ?thesis using True by simp
qed

theorem collatz_carry_cut_multiplier_reduction:
  fixes gain low cut width :: nat
  assumes bound: "cut < width"
  shows "(((gain mod 2^width) * low) div 2^cut) mod 2 =
    ((gain * low) div 2^cut) mod 2"
proof -
  let ?p = "(2::nat)^cut"
  let ?a = "gain mod 2^width * low"
  let ?b = "gain * low"
  have "2^(Suc cut) dvd (2::nat)^width"
    by (rule dvd_power_le[OF dvd_refl]) (use bound in simp)
  then have mod_div: "?p * 2 dvd (2::nat)^width"
    by (simp only: power_Suc mult.commute)
  have phase: "(gain mod 2^width) mod (?p*2) = gain mod (?p*2)"
    by (rule mod_mod_cancel[OF mod_div])
  have equal: "?a mod (?p*2) = ?b mod (?p*2)"
    by (rule mod_mult_cong[OF phase refl])
  have project: "\<And>v::nat. (v mod (?p*2)) div ?p = (v div ?p) mod 2"
  proof -
    fix v :: nat
    have split: "v mod (?p*2) = ?p * (v div ?p mod 2) + v mod ?p"
      by (rule mod_mult2_eq)
    have nonzero: "?p \<noteq> 0" by simp
    have "(v mod (?p*2)) div ?p = (v div ?p mod 2) + (v mod ?p) div ?p"
      unfolding split by (rule div_mult_self4[OF nonzero])
    then show "(v mod (?p*2)) div ?p = (v div ?p) mod 2" by simp
  qed
  show ?thesis using arg_cong[OF equal, of "\<lambda>v. v div ?p"]
    by (simp only: project)
qed

theorem collatz_centered_numerator_physical:
  fixes x tick h :: nat
  assumes headroom: "2^h dvd x+1" and tick: "tick \<le> h"
  shows "(2::nat)^tick * (physical_collatz ^^ (2*tick)) x =
    3^tick * (x+1) - 2^tick"
proof -
  have admitted_div: "2^tick dvd x+1"
    by (rule dvd_trans[OF dvd_power_le[OF dvd_refl tick] headroom])
  note exact = collatz_true_run_endpoint_exact[OF admitted_div]
  have admitted:
    "collatz_guarded_normalized_word_admitted (replicate tick True) x"
    using exact by blast
  have physical:
    "collatz_guarded_normalized_word_endpoint (replicate tick True) x =
      (physical_collatz ^^ (2*tick)) x"
    using collatz_guarded_normalized_word_refines_physical[OF admitted]
    by (simp add: count_list_replicate mult_2)
  have endpoint: "(physical_collatz ^^ (2*tick)) x + 1 =
    3^tick * ((x+1) div 2^tick)"
    using exact[THEN conjunct2] by (simp only: physical)
  have split: "(2::nat)^tick * ((x+1) div 2^tick) = x+1"
    using admitted_div by simp
  have "(2::nat)^tick * ((physical_collatz ^^ (2*tick)) x + 1) =
      2^tick * (3^tick * ((x+1) div 2^tick))"
    by (simp only: endpoint)
  also have "\<dots> = 3^tick * (2^tick * ((x+1) div 2^tick))"
    by (rule mult.left_commute)
  also have "\<dots> = 3^tick * (x+1)" by (simp only: split)
  finally have scaled: "(2::nat)^tick * ((physical_collatz ^^ (2*tick)) x + 1) =
      3^tick * (x+1)" .
  show ?thesis using scaled by (simp only: distrib_left mult_1_right)
qed

theorem collatz_centered_signal_at_admitted_phase:
  fixes x tick h gain cut :: nat
  assumes headroom: "2^h dvd x + 1" "\<not> 2^(Suc h) dvd x + 1"
    and tick: "tick \<le> h" and gain: "odd gain"
  shows "(2::nat)^tick * (physical_collatz ^^ (2*tick)) x =
      3^tick * (x+1) - 2^tick"
    and "(gain * ((x+1) mod 2^cut) + (2^cut - 2^tick)) div 2^cut =
      (gain * ((x+1) mod 2^cut)) div 2^cut + (if h < cut then 1 else 0)"
  using collatz_centered_numerator_physical[OF headroom(1) tick]
    collatz_centered_carry_correction[OF headroom tick gain] by blast+

theorem collatz_valuation_covered_first_carry_event:
  fixes x h :: nat and cuts :: "nat list"
  assumes source: "2^h dvd x + 1" and positive: "0 < h"
    and covered: "\<And>cut. cut \<in> set cuts \<Longrightarrow> cut \<le> h"
  shows "2 * (physical_collatz ^^ 2) x = 3 * (x+1) - 2"
    and "\<And>cut gain. cut \<in> set cuts \<Longrightarrow> gain \<in> {3,5,15} \<Longrightarrow>
      (gain * ((x+1) mod 2^cut)) div 2^cut = 0"
    and "\<And>cut. cut \<in> set cuts \<Longrightarrow>
      (3 * ((x+1) mod 2^cut) + (2^cut - 2)) div 2^cut = 0"
proof -
  have "1 \<le> h" using positive by simp
  then show "2 * (physical_collatz ^^ 2) x = 3 * (x+1) - 2"
    using collatz_centered_numerator_physical[OF source, of 1] by simp
  show "(gain * ((x+1) mod 2^cut)) div 2^cut = 0"
    if "cut \<in> set cuts" "gain \<in> {3,5,15}" for cut gain
    by (rule collatz_centered_cut_below_headroom(2)[OF source covered[OF that(1)]])
  show "(3 * ((x+1) mod 2^cut) + (2^cut - 2)) div 2^cut = 0"
    if "cut \<in> set cuts" for cut
    using collatz_centered_cut_below_headroom(3)[OF source covered[OF that], of 3 1]
    by simp
qed

theorem collatz_dense_unit_exact_order:
  fixes r :: nat
  assumes "2 \<le> r"
  shows "ord ((2::nat)^(r+1)) 3 = 2^(r-1)"
    and "ord ((2::nat)^(r+1)) 5 = 2^(r-1)"
  using ord_twopow_3_5[of "r+1" 3] ord_twopow_3_5[of "r+1" 5] assms
  by simp_all

lemma collatz_exact_headroom_first_cut:
  fixes center h :: nat
  assumes headroom: "2^h dvd center" "\<not> 2^(Suc h) dvd center"
  shows "center mod 2^(Suc h) = 2^h"
proof -
  obtain u where factor: "center = 2^h * u"
    using headroom(1) by (auto elim: dvdE)
  have odd: "odd u"
  proof (rule ccontr)
    assume "\<not> odd u"
    then obtain z where "u = 2*z" by (auto elim: evenE)
    then have "2^(Suc h) dvd center"
      using factor by (simp add: power_Suc algebra_simps)
    with headroom(2) show False by contradiction
  qed
  show ?thesis unfolding factor power_Suc
    using odd by (simp add: mod_mult_mult1 odd_iff_mod_2_eq_one)
qed

lemma collatz_carry_parity_is_unit_bit:
  fixes a u j :: nat
  assumes "odd a"
  shows "even ((a * (u mod 2^j)) div 2^j) \<longleftrightarrow>
    (bit (a*u) j \<longleftrightarrow> bit u j)"
proof -
  have source: "u = 2^j * (u div 2^j) + u mod 2^j"
    using div_mult_mod_eq[of u "2^j"] by (simp add: mult.commute)
  have split: "a*u = 2^j * (a*(u div 2^j)) + a*(u mod 2^j)"
  proof -
    have "a*u = a*(2^j * (u div 2^j) + u mod 2^j)"
      by (rule arg_cong[OF source])
    also have "\<dots> = 2^j * (a*(u div 2^j)) + a*(u mod 2^j)"
      by (simp only: algebra_simps)
    finally show ?thesis .
  qed
  have quotient: "(a*u) div 2^j =
      a*(u div 2^j) + (a*(u mod 2^j)) div 2^j"
    by (simp only: split) simp
  have product_parity: "even (a * (u div 2^j)) \<longleftrightarrow> even (u div 2^j)"
    using assms by simp
  show ?thesis
    unfolding bit_iff_odd quotient
    using product_parity by (cases "even (u div 2^j)";
      cases "even ((a*(u mod 2^j)) div 2^j)"; simp)
qed

theorem collatz_sparse_joint_carry_mask:
  fixes a b u cuts :: nat
  assumes "odd a" "odd b"
  shows "(cuts AND ((a*u XOR u) OR (b*u XOR u) OR (a*b*u XOR u)) = 0) =
    (\<forall>j. bit cuts j \<longrightarrow>
      even ((a * (u mod 2^j)) div 2^j) \<and>
      even ((b * (u mod 2^j)) div 2^j) \<and>
      even (((a*b) * (u mod 2^j)) div 2^j))"
proof -
  have "odd (a*b)" using assms by simp
  have zero: "(cuts AND ((a*u XOR u) OR (b*u XOR u) OR (a*b*u XOR u)) = 0) =
    (\<forall>j. bit cuts j \<longrightarrow>
      bit (a*u) j = bit u j \<and> bit (b*u) j = bit u j \<and> bit (a*b*u) j = bit u j)"
  proof
    assume equal: "(cuts AND ((a*u XOR u) OR (b*u XOR u) OR (a*b*u XOR u))) = 0"
    show "\<forall>j. bit cuts j \<longrightarrow>
      bit (a*u) j = bit u j \<and> bit (b*u) j = bit u j \<and> bit (a*b*u) j = bit u j"
    proof (intro allI impI)
      fix j assume selected: "bit cuts j"
      have "\<not> bit (cuts AND ((a*u XOR u) OR (b*u XOR u) OR (a*b*u XOR u))) j"
        unfolding equal by simp
      then show "bit (a*u) j = bit u j \<and> bit (b*u) j = bit u j \<and> bit (a*b*u) j = bit u j"
        using selected by (simp add: bit_and_iff bit_or_iff bit_xor_iff)
    qed
  next
    assume lanes: "\<forall>j. bit cuts j \<longrightarrow>
      bit (a*u) j = bit u j \<and> bit (b*u) j = bit u j \<and> bit (a*b*u) j = bit u j"
    show "(cuts AND ((a*u XOR u) OR (b*u XOR u) OR (a*b*u XOR u))) = 0"
      by (rule bit_eqI) (use lanes in \<open>auto simp: bit_and_iff bit_or_iff bit_xor_iff\<close>)
  qed
  show ?thesis
    using collatz_carry_parity_is_unit_bit[OF assms(1)]
      collatz_carry_parity_is_unit_bit[OF assms(2)]
      collatz_carry_parity_is_unit_bit[OF \<open>odd (a*b)\<close>]
    by (simp add: zero)
qed

lemma collatz_sparse_wrapped_row:
  fixes x gain width phase :: nat
  shows "((\<lambda>row. take_bit width (row * take_bit width gain)) ^^ phase)
      (take_bit width x) = take_bit width (x * gain^phase)"
  by (induction phase)
    (simp_all add: take_bit_mult power_Suc algebra_simps)

lemma collatz_sparse_wrapped_mask:
  fixes x a b ab cuts width :: nat
  assumes "\<And>j. bit cuts j \<Longrightarrow> j < width"
  shows "cuts AND ((take_bit width a XOR take_bit width x) OR
      (take_bit width b XOR take_bit width x) OR
      (take_bit width ab XOR take_bit width x)) =
    cuts AND ((a XOR x) OR (b XOR x) OR (ab XOR x))"
  using assms
  by (intro bit_eqI) (auto simp: bit_and_iff bit_or_iff bit_xor_iff bit_take_bit_iff)

theorem collatz_dense_parity_unit_bridge:
  fixes a u r :: nat
  assumes "odd a" "odd u"
  shows "(\<forall>j\<in>{1..r}. even ((a * (u mod 2^j)) div 2^j)) \<longleftrightarrow>
    (a*u) mod 2^(r+1) = u mod 2^(r+1)"
proof -
  have bit0: "bit (a*u) 0 = bit u 0" using assms by (simp add: bit_iff_odd)
  have bits: "((\<forall>j\<in>{1..r}. bit (a*u) j = bit u j)) \<longleftrightarrow>
      take_bit (r+1) (a*u) = take_bit (r+1) u"
  proof
    assume equal: "\<forall>j\<in>{1..r}. bit (a*u) j = bit u j"
    show "take_bit (r+1) (a*u) = take_bit (r+1) u"
    proof (rule bit_eqI)
      fix n
      assume "possible_bit TYPE(nat) n"
      show "bit (take_bit (r+1) (a*u)) n = bit (take_bit (r+1) u) n"
      proof (cases "n < r+1")
        case True
        have "bit (a*u) n = bit u n"
          using equal bit0 True by (cases n) auto
        with True show ?thesis by (simp only: bit_take_bit_iff)
      next
        case False
        then show ?thesis by (simp only: bit_take_bit_iff) simp
      qed
    qed
  next
    assume equal: "take_bit (r+1) (a*u) = take_bit (r+1) u"
    show "\<forall>j\<in>{1..r}. bit (a*u) j = bit u j"
    proof (intro ballI)
      fix j assume "j \<in> {1..r}"
      then have bound: "j < r+1" by simp
      have "bit (take_bit (r+1) (a*u)) j = bit (take_bit (r+1) u) j"
        by (rule arg_cong[OF equal])
      with bound show "bit (a*u) j = bit u j"
        by (simp only: bit_take_bit_iff) simp
    qed
  qed
  have residues: "((\<forall>j\<in>{1..r}. bit (a*u) j = bit u j)) \<longleftrightarrow>
      (a*u) mod 2^(r+1) = u mod 2^(r+1)"
    using bits by (simp only: take_bit_eq_mod)
  then show ?thesis using collatz_carry_parity_is_unit_bit[OF assms(1)] by simp
qed

lemma collatz_carry_strip_source_valuation:
  fixes a u h j :: nat
  shows "(a * ((2^h*u) mod 2^(h+j))) div 2^(h+j) =
    (a * (u mod 2^j)) div 2^j"
  by (simp add: power_add mod_mult_mult1 algebra_simps)

theorem collatz_dense_centered_parity_unit_bridge:
  fixes a center u h r :: nat
  assumes factor: "center = 2^h*u" and odd: "odd a" "odd u"
  shows "(\<forall>j\<in>{1..r}.
      even ((a * (center mod 2^(h+j))) div 2^(h+j))) \<longleftrightarrow>
    (a*u) mod 2^(r+1) = u mod 2^(r+1)"
  unfolding factor collatz_carry_strip_source_valuation
  by (rule collatz_dense_parity_unit_bridge[OF odd])

theorem collatz_dense_centered_parity_unit_return:
  fixes a center u h r :: nat
  assumes factor: "center = 2^h*u" and odd: "odd a" "odd u"
  shows "(\<forall>j\<in>{1..r}.
      even ((a * (center mod 2^(h+j))) div 2^(h+j))) \<longleftrightarrow>
    a mod 2^(r+1) = 1"
proof -
  have coprime: "coprime u (2^(r+1))" using odd(2) by simp
  have cancel: "[a*u = 1*u] (mod 2^(r+1)) \<longleftrightarrow>
      [a = 1] (mod 2^(r+1))"
    by (rule cong_mult_rcancel_nat[OF coprime])
  show ?thesis using collatz_dense_centered_parity_unit_bridge[OF factor odd] cancel
    by (simp add: cong_def)
qed

lemma collatz_first_active_joint_unit_return:
  "(3::nat)^1 mod 4 \<noteq> 1 \<and>
    (3::nat)^2 mod 4 = 1 \<and> (5::nat)^2 mod 4 = 1 \<and>
    (15::nat)^2 mod 4 = 1"
  by simp

theorem collatz_dense_unit_first_return:
  fixes r t :: nat
  assumes "2 \<le> r" "0 < t"
    and "(3::nat)^t mod 2^(r+1) = 1"
  shows "2^(r-1) \<le> t"
proof -
  have order: "ord ((2::nat)^(r+1)) 3 = 2^(r-1)"
    by (rule collatz_dense_unit_exact_order(1)[OF assms(1)])
  have "ord ((2::nat)^(r+1)) 3 dvd t"
    using ord_divides'[of "3::nat" t "(2::nat)^(r+1)"] assms(3)
    by (simp add: cong_def)
  then show ?thesis using order assms(2) by (auto intro: dvd_imp_le)
qed

theorem collatz_dense_joint_return:
  fixes r :: nat
  assumes "2 \<le> r"
  shows "(3::nat)^(2^(r-1)) mod 2^(r+1) = 1"
    and "(5::nat)^(2^(r-1)) mod 2^(r+1) = 1"
    and "(15::nat)^(2^(r-1)) mod 2^(r+1) = 1"
proof -
  note orders = collatz_dense_unit_exact_order[OF assms]
  show three: "(3::nat)^(2^(r-1)) mod 2^(r+1) = 1"
    using ord_divides'[of "3::nat" "(2::nat)^(r-1)" "(2::nat)^(r+1)"] orders(1) assms
    by (simp add: cong_def)
  show five: "(5::nat)^(2^(r-1)) mod 2^(r+1) = 1"
    using ord_divides'[of "5::nat" "(2::nat)^(r-1)" "(2::nat)^(r+1)"] orders(2) assms
    by (simp add: cong_def)
  have factor: "(15::nat) = 3*5" by simp
  have "(15::nat)^(2^(r-1)) mod 2^(r+1) =
      ((3::nat)^(2^(r-1)) * (5::nat)^(2^(r-1))) mod 2^(r+1)"
    by (simp only: factor power_mult_distrib)
  also have "\<dots> = (((3::nat)^(2^(r-1)) mod 2^(r+1)) *
      ((5::nat)^(2^(r-1)) mod 2^(r+1))) mod 2^(r+1)"
    by (rule mod_mult_eq[symmetric])
  also have "\<dots> = 1" using three five by simp
  finally show "(15::nat)^(2^(r-1)) mod 2^(r+1) = 1" .
qed

lemma collatz_cartier_affine_power:
  fixes delta modulus q :: nat
  assumes square: "modulus dvd delta * delta"
  shows "[(1 + delta)^q = 1 + q * delta] (mod modulus)"
proof (induction q)
  case 0
  show ?case by simp
next
  case (Suc q)
  have left: "[(1 + delta)^q * (1 + delta) =
      (1 + q * delta) * (1 + delta)] (mod modulus)"
    by (rule cong_mult[OF Suc.IH cong_refl])
  have expansion: "(1 + q * delta) * (1 + delta) =
      (1 + Suc q * delta) + (delta * delta) * q"
    by (simp add: algebra_simps)
  have zero: "[(delta * delta) * q = 0] (mod modulus)"
    using dvd_mult2[OF square, of q] by (simp add: cong_def)
  have right: "[(1 + q * delta) * (1 + delta) =
       1 + Suc q * delta] (mod modulus)"
    unfolding expansion using cong_add[OF cong_refl[of "1 + Suc q * delta"] zero]
    by simp
  show ?case using cong_trans[OF left right] by (simp only: power_Suc2)
qed

theorem collatz_cartier_affine_section:
  fixes base stride_log width start q :: nat
  assumes base: "base = 3 \<or> base = 5 \<or> base = 15"
    and stride: "1 \<le> stride_log"
    and precision: "width \<le> (stride_log + 2) + (stride_log + 2)"
  shows "[base^(start + 2^stride_log * q) =
      base^start * (1 + q * (base^(2^stride_log) - 1))] (mod 2^width)"
proof -
  let ?step = "base^(2^stride_log)"
  let ?scale = "(2::nat)^(stride_log + 2)"
  let ?delta = "?step - 1"
  have r: "2 \<le> stride_log + 1" using stride by simp
  have unit: "?step mod ?scale = 1"
    using base collatz_dense_joint_return[OF r] by auto
  have step_value: "?step = 1 + ?scale * (?step div ?scale)"
    using mod_mult_div_eq[of ?step ?scale] unit by (simp add: algebra_simps)
  have factoring: "?delta = ?scale * (?step div ?scale)" using step_value by simp
  have square: "(2::nat)^width dvd ?scale * ?scale"
    using le_imp_power_dvd[OF precision, of "2::nat"] by (simp only: power_add)
  have modular_square: "(2::nat)^width dvd ?delta * ?delta"
    unfolding factoring
    using dvd_mult2[OF square, of "(?step div ?scale) * (?step div ?scale)"]
    by (simp add: algebra_simps)
  have "[(1 + ?delta)^q = 1 + q * ?delta] (mod 2^width)"
    by (rule collatz_cartier_affine_power[OF modular_square])
  then have "[base^start * (1 + ?delta)^q =
       base^start * (1 + q * ?delta)] (mod 2^width)"
    by (rule cong_mult[OF cong_refl])
  moreover have "1 + ?delta = ?step" using step_value by simp
  ultimately show ?thesis by (simp add: power_add power_mult)
qed

theorem collatz_dense_carry_earliest:
  fixes center u h r t :: nat
  assumes factor: "center = 2^h*u" and odd: "odd u"
    and r: "2 \<le> r" and positive: "0 < t"
    and event: "\<forall>j\<in>{1..r}.
      even ((3^t * (center mod 2^(h+j))) div 2^(h+j))"
  shows "2^(r-1) \<le> t"
proof -
  have return: "(3::nat)^t mod 2^(r+1) = 1"
    using collatz_dense_centered_parity_unit_return[where a="3^t" and r=r, OF factor]
      event odd by simp
  show ?thesis by (rule collatz_dense_unit_first_return[OF r positive return])
qed

theorem collatz_dense_carry_joint_witness:
  fixes center u h r :: nat
  assumes factor: "center = 2^h*u" and odd: "odd u" and r: "2 \<le> r"
  shows "\<forall>j\<in>{1..r}. even ((3^(2^(r-1)) * (center mod 2^(h+j))) div 2^(h+j))"
    and "\<forall>j\<in>{1..r}. even ((5^(2^(r-1)) * (center mod 2^(h+j))) div 2^(h+j))"
    and "\<forall>j\<in>{1..r}. even ((15^(2^(r-1)) * (center mod 2^(h+j))) div 2^(h+j))"
  using collatz_dense_centered_parity_unit_return[where a="3^(2^(r-1))" and r=r, OF factor]
    collatz_dense_centered_parity_unit_return[where a="5^(2^(r-1))" and r=r, OF factor]
    collatz_dense_centered_parity_unit_return[where a="15^(2^(r-1))" and r=r, OF factor]
    collatz_dense_joint_return[OF r] odd by simp_all

theorem collatz_first_active_cut_incompatible:
  fixes t :: nat
  shows "(((3::nat)^t div 2 + 1) mod 2 = 0) \<longrightarrow>
    ((15::nat)^t div 2) mod 2 \<noteq> 0"
proof -
  have base: "[(3::nat) = 15] (mod 4)" by (simp add: cong_def)
  have "[(3::nat)^t = 15^t] (mod 4)" by (rule cong_pow[OF base])
  then have same: "(3::nat)^t mod 4 = (15::nat)^t mod 4"
    by (simp only: cong_def)
  have project: "(x mod 4) div 2 = (x div 2) mod 2" for x :: nat
    using div_exp_mod_exp_eq[of x 1 1] by simp
  have "((3::nat)^t div 2) mod 2 = ((15::nat)^t div 2) mod 2"
    using arg_cong[OF same, of "\<lambda>x. x div 2"] by (simp only: project)
  then show ?thesis by presburger
qed

theorem collatz_corrected_first_cut_excludes_joint_hit:
  fixes center h tick :: nat
  assumes headroom: "2^h dvd center" "\<not> 2^(Suc h) dvd center"
    and tick: "tick \<le> h"
    and corrected:
      "((3^tick * (center mod 2^(Suc h)) +
        (2^(Suc h) - 2^tick)) div 2^(Suc h)) mod 2 = 0"
  shows "((15^tick * (center mod 2^(Suc h))) div 2^(Suc h)) mod 2 \<noteq> 0"
proof -
  have low: "center mod 2^(Suc h) = 2^h"
    by (rule collatz_exact_headroom_first_cut[OF headroom])
  have correction:
    "(3^tick * (center mod 2^(Suc h)) +
        (2^(Suc h) - 2^tick)) div 2^(Suc h) =
      (3^tick * (center mod 2^(Suc h))) div 2^(Suc h) + 1"
    using collatz_centered_carry_correction[
      where gain="3^tick" and cut="Suc h", OF headroom tick]
    by simp
  have quotient: "(a * 2^h) div 2^(Suc h) = a div 2" for a :: nat
    by (simp add: power_Suc mult.commute)
  show ?thesis
    using corrected correction collatz_first_active_cut_incompatible[of tick]
    by (simp only: low quotient) blast
qed

lemma collatz_pending_odd_input_has_even_output:
  assumes "odd x"
  shows "even (physical_collatz x)"
  using assms by (simp add: physical_collatz_def)

ML \<open>
  val checked = @{thms collatz_centered_carry_correction
    collatz_centered_cut_below_headroom
    collatz_carry_cut_multiplier_reduction collatz_centered_numerator_physical
    collatz_centered_signal_at_admitted_phase collatz_valuation_covered_first_carry_event
    collatz_dense_unit_exact_order collatz_dense_unit_first_return
    collatz_exact_headroom_first_cut collatz_carry_parity_is_unit_bit
    collatz_dense_parity_unit_bridge collatz_sparse_joint_carry_mask
    collatz_sparse_wrapped_row collatz_sparse_wrapped_mask
    collatz_carry_strip_source_valuation collatz_dense_centered_parity_unit_bridge
    collatz_dense_centered_parity_unit_return
    collatz_dense_joint_return collatz_cartier_affine_power
    collatz_cartier_affine_section collatz_first_active_joint_unit_return
    collatz_dense_carry_earliest collatz_dense_carry_joint_witness
    collatz_first_active_cut_incompatible
    collatz_corrected_first_cut_excludes_joint_hit
    collatz_pending_odd_input_has_even_output};
  val _ = if null (Thm_Deps.all_oracles checked) then ()
    else error "Collatz corrected carry signal depends on an oracle";
  val _ = if Thm_Deps.has_skip_proof checked
    then error "Skipped Collatz corrected carry signal proof" else ();
\<close>

end
