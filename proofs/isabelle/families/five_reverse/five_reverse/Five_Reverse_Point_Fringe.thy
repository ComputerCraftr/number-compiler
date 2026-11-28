theory Five_Reverse_Point_Fringe
  imports Five_Reverse_Point_Receiving
begin

definition fringe_cell :: "nat list \<Rightarrow> int \<Rightarrow> nat" where
  "fringe_cell w j = (if j<0 then 0 else reflected_padded_source w (nat j))"

lemma fringe_cell_nat [simp]:
  "fringe_cell w (int j) = reflected_padded_source w j"
  by (simp add: fringe_cell_def)

lemma fringe_cell_decimal:
  assumes "reflected_decimal w"
  shows "fringe_cell w j < 10"
  by (simp add: fringe_cell_def five_point_word_digit[OF assms, symmetric]
      five_point_digit_def)

lemma fringe_previous_nat:
  "reflected_previous (reflected_padded_source w) j = fringe_cell w (int j-1)"
  by (cases j) (simp_all add: reflected_previous_def fringe_cell_def)

lemma fringe_cell_outside:
  "\<not> (0\<le>j \<and> j<int (length w)) \<Longrightarrow> fringe_cell w j=0"
  by (cases "j<0") (simp_all add: fringe_cell_def reflected_padded_source_def nat_less_iff)

lemma fringe_cell_reversal:
  "fringe_cell (rev w) j = fringe_cell w (int (length w)-1-j)"
proof (cases "0\<le>j \<and> j<int (length w)")
  case True
  then have inside: "nat j<length w" by (simp add: nat_less_iff)
  have nonneg: "0\<le>int (length w)-1-j" using True by arith
  have coord: "int (length w-Suc (nat j))=int (length w)-1-j"
    using True inside by (simp add: of_nat_diff)
  have index: "nat (int (length w)-1-j)=length w-Suc (nat j)"
    by (simp only: coord[symmetric] nat_int)
  have "length w-Suc (nat j)<length w" using inside by arith
  with True inside nonneg index show ?thesis
    by (simp add: fringe_cell_def reflected_padded_source_def rev_nth)
next
  case False
  then have right: "\<not> (0\<le>int (length w)-1-j \<and> int (length w)-1-j<int (length w))"
    by arith
  show ?thesis
    using fringe_cell_outside[of j "rev w"] fringe_cell_outside[OF right] False by simp
qed

lemma fringe_multiply_radix:
  fixes m a b :: nat
  assumes "m=2 \<or> m=5" "b<10"
  shows "(m*a + m*b div 10) mod 10 = m*(a mod (10 div m)) + b div (10 div m)"
proof -
  let ?q = "10 div m"
  have positive: "?q>0" and base: "m*?q=10" using assms(1) by auto
  have carry: "m*b div 10=b div ?q"
    by (subst base[symmetric]) (simp add: mult.commute)
  have product: "m*(a div ?q)*?q=10*(a div ?q)"
    using base by (metis mult.assoc mult.commute)
  have split: "m*a=10*(a div ?q)+m*(a mod ?q)"
    using arg_cong[OF div_mult_mod_eq[of a ?q], of "\<lambda>x. m*x"]
    by (simp only: distrib_left mult.assoc[symmetric] product)
  have inlet: "b div ?q<m" using assms(2) positive base
    by (simp add: div_less_iff_less_mult)
  have "a mod ?q < ?q" using positive by simp
  then have "m * Suc (a mod ?q) \<le> m*?q"
    by (intro mult_le_mono2) simp
  then have small: "m*(a mod ?q)+b div ?q<10"
    using inlet base by (simp; arith)
  show ?thesis by (simp add: split carry add.assoc mod_less[OF small])
qed

lemma fringe_cell_multiply:
  assumes m: "m=2 \<or> m=5" and dec: "reflected_decimal w"
  shows "fringe_cell (reflected_padded_multiply m w) j =
     (m * fringe_cell w j + m * fringe_cell w (j-1) div 10) mod 10"
proof (cases "j<0")
  case True
  then show ?thesis by (simp add: fringe_cell_def)
next
  case False
  have prev: "reflected_previous (reflected_padded_source w) (nat j) =
      fringe_cell w (j-1)"
    using False by (simp add: fringe_previous_nat)
  have local: "fringe_cell (reflected_padded_multiply m w) j =
      m * (fringe_cell w j mod (10 div m)) + fringe_cell w (j-1) div (10 div m)"
    using False prev reflected_padded_multiply_M_source[OF m dec, of "nat j"]
    by (simp add: fringe_cell_def reflected_M_digit_def)
  have bound: "fringe_cell w (j-1)<10" by (rule fringe_cell_decimal[OF dec])
  show ?thesis using local fringe_multiply_radix[OF m bound, of "fringe_cell w j"] by simp
qed

theorem fringe_physical_step:
  assumes m: "m=2 \<or> m=5" and dec: "reflected_decimal w"
  shows "fringe_cell (reflected_physical_word m w) j =
     (m * fringe_cell w (int (length w)-1-j) +
      m * fringe_cell w (int (length w)-j) div 10) mod 10"
proof -
  have trimmed: "fringe_cell (reflected_trim_high v) j = fringe_cell v j" for v
    by (simp add: fringe_cell_def five_point_padded_trim)
  have rev_dec: "reflected_decimal (rev w)" using dec by simp
  show ?thesis unfolding reflected_physical_word_def trimmed
    using fringe_cell_multiply[OF m rev_dec, of j]
    by (simp add: fringe_cell_reversal)
qed

lemma fringe_cell_E:
  assumes dec: "reflected_decimal w"
  shows "fringe_cell (reflected_padded_E 5 w) j =
    fringe_cell w j div 2 + 5 * (fringe_cell w (j-1) mod 2)"
proof (cases "j<0")
  case True
  then show ?thesis by (simp add: fringe_cell_def)
next
  case False
  have prev: "reflected_previous (reflected_padded_source w) (nat j) =
      fringe_cell w (j-1)"
    using False by (simp add: fringe_previous_nat)
  then show ?thesis using False five_point_E_at[OF dec, of "nat j"]
    by (simp add: fringe_cell_def reflected_E_digit_def)
qed

lemma fringe_zero_before_trim:
  assumes dec: "reflected_decimal w"
    and t: "t=five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and before: "j<int t"
  shows "fringe_cell (reflected_padded_E 5 w) j = 0"
proof (cases "j<0")
  case True
  then show ?thesis by (simp add: fringe_cell_def)
next
  case False
  have bound: "t\<le>2" using t by (simp add: five_point_trim_def)
  have low: "j=0 \<or> j=1" using False before bound by arith
  have zero: "reflected_padded_source w 0=0" using t False before
    by (auto simp: five_point_trim_def split: if_splits)
  have one: "reflected_padded_source w 1=1" if "j=1"
    using t before that by (auto simp: five_point_trim_def split: if_splits)
  show ?thesis using low zero one fringe_cell_E[OF dec, of 0] fringe_cell_E[OF dec, of 1]
    by (elim disjE; simp add: fringe_cell_def)
qed

lemma fringe_cell_drop_at_trim:
  assumes dec: "reflected_decimal w"
    and t: "t=five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "fringe_cell (drop t (reflected_padded_E 5 w)) j =
    fringe_cell (reflected_padded_E 5 w) (j+int t)"
proof (cases "j<0")
  case True
  then show ?thesis using fringe_zero_before_trim[OF dec t, of "j+int t"]
    by (simp add: fringe_cell_def)
next
  case False
  then have j: "int (nat j)=j" by simp
  have "nat (j+int t)=t+nat j" by (metis j nat_int_add add.commute)
  then show ?thesis using False by (simp add: fringe_cell_def five_point_padded_drop)
qed

lemma fringe_two_word:
  assumes dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and t: "t=five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "fringe_cell (five_point_two_word w) j =
    five_point_stencil (fringe_cell w (j+int t-2)) (fringe_cell w (j+int t-1))
      (fringe_cell w (j+int t))"
proof -
  let ?e = "reflected_padded_E 5 w"
  have m: "(5::nat)=2 \<or> 5=5" by simp
  have e_dec: "reflected_decimal ?e" by (rule reflected_padded_E_decimal[OF m dec])
  have drop_dec: "reflected_decimal (drop t ?e)"
    using e_dec by (auto simp: list_all_iff in_set_dropD)
  have two: "five_point_two_word w =
      reflected_trim_high (reflected_padded_multiply 5 (drop t ?e))"
    using five_point_E_trim[OF dec border] t
    by (simp only: five_point_two_word_def reflected_physical_two_step_padded reflected_trim_low_def[symmetric])
  have previous: "j-1+int t=j+int t-1" by arith
  have offsets: "j+int t-1-1=j+int t-2" by arith
  have sm: "fringe_cell (drop t ?e) k<10" for k
    by (rule fringe_cell_decimal[OF drop_dec])
  have trim: "fringe_cell (reflected_trim_high v) j=fringe_cell v j" for v
    by (simp add: fringe_cell_def five_point_padded_trim)
  have digit: "fringe_cell (five_point_two_word w) j =
      5 * (fringe_cell (drop t ?e) j mod 2) + fringe_cell (drop t ?e) (j-1) div 2"
    unfolding two trim
    using fringe_cell_multiply[OF m drop_dec, of j]
      fringe_multiply_radix[OF m sm[of "j-1"], of "fringe_cell (drop t ?e) j"]
    by simp
  have current: "fringe_cell (drop t ?e) j =
      5*(fringe_cell w (j+int t-1) mod 2) + fringe_cell w (j+int t) div 2"
    by (simp only: fringe_cell_drop_at_trim[OF dec t] fringe_cell_E[OF dec]; rule add.commute)
  have prior: "fringe_cell (drop t ?e) (j-1) =
      5*(fringe_cell w (j+int t-2) mod 2) + fringe_cell w (j+int t-1) div 2"
    by (simp only: fringe_cell_drop_at_trim[OF dec t] previous fringe_cell_E[OF dec] offsets;
        rule add.commute)
  show ?thesis by (simp only: digit current prior five_point_stencil_def)
qed

definition five_fringe_read :: "nat list \<Rightarrow> int \<Rightarrow> nat" where
  "five_fringe_read w k =
    five_point_byte (five_point_seam [fringe_cell w (k-2),fringe_cell w (k-1),
      fringe_cell w k, fringe_cell w (k+1)]) (fringe_cell w (k+2))"

theorem five_fringe_read_four:
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w=w"
    and image: "five_point_image (decimal_lsd_value w)"
    and cut: "i=k+five_point_align (fringe_cell w 0) (fringe_cell w 1) (fringe_cell w 2)"
  shows "five_fringe_read w k = fringe_cell (five_point_two_word (five_point_two_word w)) i"
proof -
  let ?w2 = "five_point_two_word w"
  let ?s = "reflected_padded_source w"
  let ?m = "reflected_padded_source ?w2"
  let ?t = "five_point_trim (?s 0) (?s 1)"
  let ?u = "five_point_trim (?m 0) (?m 1)"
  have cell: "fringe_cell w j < 10" for j by (rule fringe_cell_decimal[OF dec])
  have border: "five_point_border (?s 0) (?s 1)"
    using five_point_image_border[OF image] by (simp only: five_point_word_digit[OF dec])
  have dec2: "reflected_decimal ?w2" by (rule five_point_two_decimal[OF dec])
  have border2: "five_point_border (?m 0) (?m 1)"
    using five_point_image_border[OF five_point_two_image[OF dec canonical image]]
    by (simp only: five_point_word_digit[OF dec2])
  have align: "i=k+2-int ?t-int ?u"
    using cut five_point_width_transport[OF dec border]
    by (simp add: fringe_cell_def)
  have coords: "i+int ?u-2+int ?t=k" "i+int ?u-1+int ?t=k+1"
    "i+int ?u+int ?t=k+2" using align by arith+
  have shifted: "k+1-2=k-1" "k+1-1=k" "k+2-2=k" "k+2-1=k+1" by arith+
  show ?thesis
    unfolding five_fringe_read_def
    by (simp only: five_point_receiving_exact[OF cell cell cell cell cell]
        fringe_two_word[OF dec2 border2 refl, of i]
        fringe_two_word[OF dec border refl, of "i+int ?u-2"]
        fringe_two_word[OF dec border refl, of "i+int ?u-1"]
        fringe_two_word[OF dec border refl, of "i+int ?u"] coords shifted)
qed

theorem five_fringe_read_numeric:
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w=w"
    and image: "five_point_image (decimal_lsd_value w)"
    and cut: "int i=k+five_point_align (fringe_cell w 0) (fringe_cell w 1) (fringe_cell w 2)"
  shows "five_fringe_read w k = five_point_digit (five_reverse_orbit 4 (decimal_lsd_value w)) i"
proof -
  let ?w2 = "five_point_two_word w"
  let ?w4 = "five_point_two_word ?w2"
  have dec2: "reflected_decimal ?w2" by (rule five_point_two_decimal[OF dec])
  have endpoint_value: "decimal_lsd_value ?w4=five_reverse_orbit 4 (decimal_lsd_value w)"
    using five_point_two_value[OF dec canonical] five_point_two_value[OF dec2 five_point_two_canonical]
    by (simp add: numeral_eq_Suc)
  show ?thesis using five_fringe_read_four[OF dec canonical image cut]
    by (simp only: fringe_cell_nat five_point_word_digit[OF five_point_two_decimal[OF dec2], symmetric] endpoint_value)
qed

lemma fringe_step_five:
  assumes dec: "reflected_decimal w"
  shows "fringe_cell (reflected_physical_word 5 w) j =
    5*(fringe_cell w (int (length w)-1-j) mod 2) +
    fringe_cell w (int (length w)-j) div 2"
proof -
  have m: "(5::nat)=2 \<or> 5=5" by simp
  show ?thesis using fringe_physical_step[OF m dec, of j]
    fringe_multiply_radix[OF m fringe_cell_decimal[OF dec, of "int (length w)-j"],
      of "fringe_cell w (int (length w)-1-j)"] by simp
qed

lemma fringe_image_step:
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w=w"
    and image: "five_point_image (decimal_lsd_value w)"
  shows "five_point_image (decimal_lsd_value (reflected_physical_word 5 w))"
proof -
  have m: "(5::nat)=2 \<or> 5=5" by simp
  have endpoint_value: "decimal_lsd_value (reflected_physical_word 5 w) =
    five_reverse_step (decimal_lsd_value w)"
    using reflected_physical_clock_value[OF m dec canonical, of 1]
    by (simp add: five_reverse_funpow_orbit five_reverse_step_def)
  have "0<decimal_lsd_value w" using image by (simp add: five_point_image_def)
  with endpoint_value show ?thesis unfolding five_point_image_exact
    by (intro exI[of _ "decimal_lsd_value w"]) simp
qed

lemma fringe_step_width:
  assumes dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "int (length (reflected_physical_word 5 w)) = int (length w) + 1 -
    int (five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1))"
proof -
  let ?t = "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1)"
  let ?e = "reflected_padded_E 5 w"
  have len: "length ?e = Suc (length w)"
    by (simp add: reflected_padded_E_def reflected_padded_multiply_length)
  have nonempty: "length w>0" using border by (cases w)
    (auto simp: five_point_border_def reflected_padded_source_def)
  have bound: "?t\<le>2" by (simp add: five_point_trim_def)
  have t: "?t\<le>length ?e" using len nonempty bound by arith
  have "rev (reflected_physical_word 5 w) = drop ?t ?e"
    using five_point_E_trim[OF dec border]
    by (simp only: reflected_physical_word_def reflected_reverse_trim_high
        reflected_padded_E_def reflected_trim_low_def)
  then have "length (reflected_physical_word 5 w) = length ?e - ?t"
    by (metis length_drop length_rev)
  then show ?thesis using t len by simp
qed

lemma fringe_path_image:
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w=w"
    and image: "five_point_image (decimal_lsd_value w)"
  shows "reflected_decimal ((reflected_physical_word 5 ^^ p) w) \<and>
    reflected_trim_high ((reflected_physical_word 5 ^^ p) w) = ((reflected_physical_word 5 ^^ p) w) \<and>
    five_point_image (decimal_lsd_value ((reflected_physical_word 5 ^^ p) w))"
proof (induction p)
  case 0
  show ?case using dec canonical image by simp_all
next
  case (Suc p)
  let ?v = "(reflected_physical_word 5 ^^ p) w"
  have d: "reflected_decimal ?v" and c: "reflected_trim_high ?v=?v"
    and g: "five_point_image (decimal_lsd_value ?v)" using Suc.IH by blast+
  have trim: "reflected_trim_high (reflected_physical_word 5 ?v) = reflected_physical_word 5 ?v"
    by (simp add: reflected_physical_word_def reflected_trim_high_def)
  show ?case using trim five_point_physical_decimal[OF d] fringe_image_step[OF d c g] by simp
qed

abbreviation fringe_align where
  "fringe_align w \<equiv> five_point_align (fringe_cell w 0) (fringe_cell w 1) (fringe_cell w 2)"

lemma fringe_image_border:
  assumes "reflected_decimal w" "five_point_image (decimal_lsd_value w)"
  shows "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
  using five_point_image_border[OF assms(2)] five_point_word_digit[OF assms(1)] by simp

definition fringe_head_align :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "fringe_head_align a b parity = five_point_align (5*(a mod 2))
    (a div 2+5*(b mod 2)) (b div 2+5*parity)"

lemma fringe_opposite_alignment:
  assumes "reflected_decimal w"
  defines "W \<equiv> int (length w)"
  shows "fringe_align (reflected_physical_word 5 w) =
    fringe_head_align (fringe_cell w (W-1)) (fringe_cell w (W-2)) (fringe_cell w (W-3) mod 2)"
proof -
  have out: "fringe_cell w W=0"
    unfolding W_def fringe_cell_def reflected_padded_source_def by simp
  show ?thesis
    unfolding fringe_head_align_def W_def
    using out unfolding W_def
    by (simp add: fringe_step_five[OF assms(1)] add.commute)
qed

lemma fringe_head_ambiguity:
  fixes a b :: nat
  assumes "0<a" "a<10" "b<10"
  shows "(if a\<in>{2,8} \<and> b\<in>{2,6} then
    {fringe_head_align a b 0, fringe_head_align a b 1} = {-1,0}
    else fringe_head_align a b 0 = fringe_head_align a b 1)"
proof -
  have a: "a=1 \<or> a=2 \<or> a=3 \<or> a=4 \<or> a=5 \<or> a=6 \<or> a=7 \<or> a=8 \<or> a=9"
    using assms by arith
  have b: "b=0 \<or> b=1 \<or> b=2 \<or> b=3 \<or> b=4 \<or> b=5 \<or> b=6 \<or> b=7 \<or> b=8 \<or> b=9"
    using assms by arith
  show ?thesis using a b
    by (elim disjE; simp add: fringe_head_align_def five_point_align_def insert_commute)
qed

lemma fringe_presence_at_possible_leading_digit:
  assumes "last w>0" "j<length w+1" "length w\<le>j+1"
  shows "(j<length w) = (fringe_cell w (int j)\<noteq>0)"
proof (cases "j<length w")
  case True
  then have "w\<noteq>[]" "j=length w-1" using assms(3) by auto
  then show ?thesis using True assms(1)
    by (simp add: reflected_padded_source_def last_conv_nth)
next
  case False
  then show ?thesis by (simp add: reflected_padded_source_def)
qed

theorem five_fringe_physical_width:
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w=w"
    and image: "five_point_image (decimal_lsd_value w)"
  shows "int (length (five_point_two_word (five_point_two_word w))) =
    int (length w) + fringe_align w + fringe_align (reflected_physical_word 5 w)"
proof -
  let ?step = "reflected_physical_word 5"
  let ?border = "\<lambda>v. five_point_border (reflected_padded_source v 0) (reflected_padded_source v 1)"
  let ?trim = "\<lambda>v. int (five_point_trim (reflected_padded_source v 0) (reflected_padded_source v 1))"
  have decimal: "reflected_decimal ((?step ^^ p) w)" for p
    using fringe_path_image[OF assms, of p] by blast
  have owned: "five_point_image (decimal_lsd_value ((?step ^^ p) w))" for p
    using fringe_path_image[OF assms, of p] by blast
  have border: "?border ((?step ^^ p) w)" for p
    by (rule fringe_image_border[OF decimal owned])
  have lengths: "int (length ((?step ^^ Suc p) w)) =
    int (length ((?step ^^ p) w))+1-?trim ((?step ^^ p) w)" for p
    using fringe_step_width[OF decimal[of p] border[of p]] by simp
  have align: "fringe_align ((?step ^^ p) w) =
    2-?trim ((?step ^^ p) w)-?trim ((?step ^^ Suc (Suc p)) w)" for p
    using five_point_width_transport[OF decimal[of p] border[of p]]
    by (simp add: five_point_two_word_def fringe_cell_def)
  show ?thesis using lengths[of 0] lengths[of 1] lengths[of 2] lengths[of 3]
      align[of 0] align[of 1]
    by (simp add: five_point_two_word_def numeral_eq_Suc; arith)
qed

lemma five_fringe_shifted_digit:
  "five_point_digit (n*10^p) j =
    (if j<p then 0 else five_point_digit n (j-p))"
proof (cases "j<p")
  case True
  then have p: "p=j+(p-j)" and diff: "p-j=Suc (p-Suc j)" by arith+
  have "n*(10::nat)^p div 10^j = n*10^(p-j)"
    by (subst p) (simp add: power_add mult.assoc mult.left_commute)
  also have "\<dots> mod 10=0" unfolding diff by (simp add: power_Suc)
  finally show ?thesis using True by (simp add: five_point_digit_def)
next
  case False
  then have j: "j=p+(j-p)" by arith
  have "n*(10::nat)^p div 10^j = n div 10^(j-p)"
    by (subst j) (simp add: power_add div_mult2_eq)
  then show ?thesis using False by (simp add: five_point_digit_def)
qed

definition five_fringe_window :: "nat \<Rightarrow> int \<Rightarrow> nat" where
  "five_fringe_window n p =
    (if p<0 then (n mod 100000)*10^(nat (-p)) mod 100000
     else n div 10^(nat p) mod 100000)"

lemma five_fringe_window_exact:
  assumes dec: "reflected_decimal w" and j: "j<5"
  shows "five_point_digit (five_fringe_window (decimal_lsd_value w) p) j =
    fringe_cell w (p+int j)"
proof (cases "p<0")
  case True
  let ?q = "nat (-p)"
  let ?n = "decimal_lsd_value w"
  have clip: "five_point_digit (x mod 100000) u = five_point_digit x u"
    if "u<5" for x u
    using five_point_window_digit[OF that, of x 0] by simp
  have short: "j-?q<5" using j by arith
  have "five_point_digit (five_fringe_window ?n p) j =
    (if j<?q then 0 else five_point_digit ?n (j-?q))"
    using j clip[OF j, of "?n mod 100000*10^?q"]
      clip[OF short, of ?n]
    by (simp add: True five_fringe_window_def five_fringe_shifted_digit)
  also have "\<dots> = fringe_cell w (p+int j)"
  proof -
    have q: "int ?q = -p" using True by simp
    have "(j<?q) = (int j<int ?q)" by (rule of_nat_less_iff[symmetric])
    also have "\<dots> = (p+int j<0)" unfolding q by arith
    finally have below: "j<?q \<longleftrightarrow> p+int j<0" .
    have shift: "p+int j=int j-int ?q" unfolding q by simp
    have "nat (p+int j)=nat (int j-int ?q)" by (rule arg_cong[OF shift])
    also have "\<dots>=j-?q" by (subst nat_diff_distrib') simp_all
    finally have coord: "nat (p+int j)=j-?q" .
    show ?thesis unfolding fringe_cell_def below coord
      by (simp add: five_point_word_digit[OF dec])
  qed
  finally show ?thesis .
next
  case False
  then have coord: "nat (p+int j)=nat p+j" by (simp add: nat_add_distrib)
  show ?thesis
    using False five_point_window_digit[OF j, of "decimal_lsd_value w" "nat p"] coord
    by (simp add: five_fringe_window_def fringe_cell_def five_point_word_digit[OF dec])
qed

ML \<open>
  val checked = @{thms fringe_physical_step five_fringe_read_numeric five_fringe_window_exact
    fringe_opposite_alignment fringe_head_ambiguity five_fringe_physical_width
    fringe_presence_at_possible_leading_digit};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "five-reversal fringe proof depends on oracles or skipped proofs";
\<close>

end
