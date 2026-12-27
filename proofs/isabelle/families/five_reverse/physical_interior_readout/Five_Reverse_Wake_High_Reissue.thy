theory Five_Reverse_Wake_High_Reissue
  imports Five_Reverse_Ordered_Wake
begin

text \<open>A six-pair return inserts one wake word.  Its remaining clear
budget belongs to the actual physical successor, not to an assumed repeated
high face.\<close>

theorem five_wake_six_pair_source_reissue:
  fixes w suffix :: "nat list" and h k :: nat
  assumes dec: "reflected_decimal w"
    and source: "w = five_wake_issued 0 k h @ suffix"
    and budget: "6 \<le> h"
  shows "\<exists>tail. (five_point_two_word ^^ 6) w =
    five_wake_issued 0 (Suc k) (h-6) @ tail"
proof -
  have phase: "(0::nat) < 6" by simp
  note result = five_wake_issued_horizon[OF phase dec source budget]
  show ?thesis using result by simp
qed

text \<open>The high halo is taken from the current physical word.  Its
digits are in most-significant-first order; the incoming carry at position i
comes from the preceding high digit.  The hypothesis on its length is the
explicit retained-face obligation, not an assertion of a returning face.\<close>

theorem five_wake_second_lap_high_face:
  fixes w suffix current middle high :: "nat list" and h k t halo i :: nat
  assumes dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k h @ suffix"
    and budget: "12 \<le> h" and time: "t < 6"
    and positive: "0 < i" and retained: "i < halo"
      "halo \<le> length ((five_point_two_word ^^ (6+t)) w)"
  defines "current \<equiv> (five_point_two_word ^^ (6+t)) w"
    and "middle \<equiv> reflected_physical_word 5 current"
    and "high \<equiv> take halo (rev current)"
  shows "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (Suc k) (h-6) @ tail"
    "6 \<le> h-6"
    "fringe_cell middle (int i) =
      5 * (high ! i mod 2) + high ! (i-1) div 2"
    "five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1) =
      five_point_trim (5 * (high ! 0 mod 2))
        (5 * (high ! 1 mod 2) + high ! 0 div 2)"
    "int (length (five_point_two_word current)) = int (length current) + 2 -
      int (five_wake_trim (t mod 6)) -
      int (five_point_trim (reflected_padded_source middle 0)
        (reflected_padded_source middle 1))"
proof -
  show "\<exists>tail. (five_point_two_word ^^ 6) w =
      five_wake_issued 0 (Suc k) (h-6) @ tail"
    by (rule five_wake_six_pair_source_reissue[OF dec source]) (use budget in arith)
  show "6 \<le> h-6" using budget by arith
  have phase: "(0::nat) < 6" by simp
  have before: "6+t < h" using time budget by arith
  have retained_current: "halo \<le> length current"
    using retained(2) by (simp only: current_def)
  have halo_digit: "fringe_cell (rev current) (int q) = high ! q"
    if bound: "q < halo" for q :: nat
  proof -
    have in_word: "q < length current" using bound retained_current by arith
    have source_digit: "fringe_cell (rev current) (int q) = rev current ! q"
      using in_word by (simp add: fringe_cell_nat reflected_padded_source_def)
    have selected: "high ! q = rev current ! q"
      using bound unfolding high_def by simp
    show ?thesis using source_digit selected by simp
  qed
  have prev_halo: "i-1 < halo" using positive retained(1) by arith
  note high_i = halo_digit[OF retained(1)]
    and high_prev = halo_digit[OF prev_halo]
  have prev_index: "int (length current) - int i =
      int (length current) - 1 - int (i-1)"
    using positive by (simp; linarith)
  have face_i: "fringe_cell current (int (length current)-1-int i) = high ! i"
  proof -
    have "fringe_cell current (int (length current)-1-int i) = fringe_cell (rev current) (int i)"
      by (rule sym, rule fringe_cell_reversal)
    also have "... = high ! i" by (rule high_i)
    finally show ?thesis .
  qed
  have face_prev: "fringe_cell current (int (length current)-int i) = high ! (i-1)"
  proof -
    have "fringe_cell current (int (length current)-int i) =
        fringe_cell current (int (length current)-1-int (i-1))"
      by (simp only: prev_index)
    also have "... = fringe_cell (rev current) (int (i-1))"
      by (rule sym, rule fringe_cell_reversal)
    also have "... = high ! (i-1)" by (rule high_prev)
    finally show ?thesis .
  qed
  have jpos: "0 < (2::nat)" by simp
  have jcut: "2 \<le> 2 + five_wake_trim ((0+(6+t)) mod 6)" by simp
  note physical = five_wake_physical_ordered_faces[where p=0 and k=k and T=h
      and w=w and t="6+t" and j=2, OF phase dec canonical source before jpos jcut]
  have readout: "fringe_cell middle (int i) =
      5*(fringe_cell current (int (length current)-1-int i) mod 2) +
        fringe_cell current (int (length current)-int i) div 2"
    using physical(4)[where x="int i"] by (simp only: current_def middle_def)
  show "fringe_cell middle (int i) =
      5 * (high ! i mod 2) + high ! (i-1) div 2"
    using readout by (simp only: face_i face_prev)
  have two: "1 < halo" using positive retained by arith
  have zero_halo: "0 < halo" using two by arith
  note halo0 = halo_digit[OF zero_halo] and halo1 = halo_digit[OF two]
  have high0: "fringe_cell current (int (length current)-1) = high ! 0"
  proof -
    have "fringe_cell current (int (length current)-1) = fringe_cell (rev current) 0"
      using fringe_cell_reversal[where w=current and j=0] by simp
    also have "... = high ! 0" using halo0 by simp
    finally show ?thesis .
  qed
  have high1: "fringe_cell current (int (length current)-1-1) = high ! 1"
  proof -
    have "fringe_cell current (int (length current)-1-1) = fringe_cell (rev current) 1"
      using fringe_cell_reversal[where w=current and j=1] by simp
    also have "... = high ! 1" using halo1 by simp
    finally show ?thesis .
  qed
  have outside: "fringe_cell current (int (length current)) = 0"
    by (rule fringe_cell_outside) simp
  have middle_zero: "fringe_cell middle 0 = reflected_padded_source middle 0"
    by (simp add: fringe_cell_def)
  have middle_one: "fringe_cell middle 1 = reflected_padded_source middle 1"
    by (simp add: fringe_cell_def)
  have m0: "reflected_padded_source middle 0 = 5 * (high ! 0 mod 2)"
    using physical(4)[where x=0] high0 outside middle_zero
    by (simp only: current_def middle_def; simp)
  have m1: "reflected_padded_source middle 1 =
      5 * (high ! 1 mod 2) + high ! 0 div 2"
    using physical(4)[where x=1] high0 high1 middle_one
    by (simp only: current_def middle_def; simp)
  show "five_point_trim (reflected_padded_source middle 0) (reflected_padded_source middle 1) =
      five_point_trim (5 * (high ! 0 mod 2))
        (5 * (high ! 1 mod 2) + high ! 0 div 2)"
    by (simp only: m0 m1)
  show "int (length (five_point_two_word current)) = int (length current) + 2 -
      int (five_wake_trim (t mod 6)) -
      int (five_point_trim (reflected_padded_source middle 0)
        (reflected_padded_source middle 1))"
    using physical(5) by (simp add: current_def middle_def mod_add_left_eq)
qed

text \<open>The edge kernel consumes one face cell plus the physical trailing
zero strip at each tick.  The source image law bounds that strip independently
of the separate trim of the padded chart.\<close>

definition five_wake_physical_zero_strip :: "nat list \<Rightarrow> nat" where
  "five_wake_physical_zero_strip w = length (takeWhile (\<lambda>d. d=0) w)"

lemma five_wake_border_zero_strip:
  assumes border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "five_wake_physical_zero_strip w =
    (if reflected_padded_source w 0 = 0 then 1 else 0)"
proof (cases w)
  case Nil
  then show ?thesis using border
    by (simp add: five_point_border_def reflected_padded_source_def)
next
  case (Cons a rest)
  then show ?thesis using border
    by (cases rest; auto simp: five_wake_physical_zero_strip_def five_point_border_def
        reflected_padded_source_def)
qed

lemma five_wake_two_zero_credits:
  fixes z :: "nat \<Rightarrow> nat" and n :: nat
  assumes bound: "\<And>j. j < n \<Longrightarrow> z j \<le> 1"
    and first: "z 0 = 0" and fifth: "z 4 = 0" and horizon: "5 \<le> n"
  shows "(\<Sum>j<n. z j) + 2 \<le> n"
proof -
  have point: "z j + (if j=0 then 1 else 0) + (if j=4 then 1 else 0) \<le> 1"
    if "j < n" for j :: nat
    using bound[OF that] first fifth by (cases "j=0"; cases "j=4"; auto)
  have sums: "(\<Sum>j<n. z j + (if j=0 then 1 else 0) + (if j=4 then 1 else 0))
      \<le> (\<Sum>j<n. 1::nat)"
    by (rule sum_mono) (use point in auto)
  have zero: "(\<Sum>j<n. if j=0 then (1::nat) else 0) = 1" using horizon by simp
  have four: "(\<Sum>j<n. if j=4 then (1::nat) else 0) = 1" using horizon by simp
  show ?thesis using sums by (simp add: sum.distrib zero four)
qed

theorem five_wake_source_halo_contraction:
  fixes w suffix :: "nat list" and k T j :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix"
    and horizon: "3 \<le> T" and prefix: "j \<le> 2*T"
  defines "strip \<equiv> \<lambda>n. five_wake_physical_zero_strip ((reflected_physical_word 5 ^^ n) w)"
  shows "(\<Sum>n<2*T. strip n) + 2 \<le> 2*T"
    "5 \<le> (3 + 2*(2*T)) - (j + (\<Sum>n<j. strip n))"
proof -
  have phase: "(0::nat) < 6" by simp
  have source_border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF phase source] by blast
  have image: "five_point_image (decimal_lsd_value w)"
    by (rule five_wake_border_image[OF dec source_border])
  have strip_bound: "strip n \<le> 1" for n :: nat
  proof -
    have path: "reflected_decimal ((reflected_physical_word 5 ^^ n) w) \<and>
        reflected_trim_high ((reflected_physical_word 5 ^^ n) w) = ((reflected_physical_word 5 ^^ n) w) \<and>
        five_point_image (decimal_lsd_value ((reflected_physical_word 5 ^^ n) w))"
      by (rule fringe_path_image[OF dec canonical image])
    have border: "five_point_border
        (reflected_padded_source ((reflected_physical_word 5 ^^ n) w) 0)
        (reflected_padded_source ((reflected_physical_word 5 ^^ n) w) 1)"
      by (rule fringe_image_border) (use path in blast)+
    show ?thesis unfolding strip_def
      using five_wake_border_zero_strip[OF border] by simp
  qed
  have strip0: "strip 0 = 0" unfolding strip_def
    using source by (simp add: five_wake_physical_zero_strip_def five_wake_issued_def
      five_wake_edge_def)
  have two: "2 \<le> T" using horizon by arith
  obtain tail where raw_two: "(five_point_two_word ^^ 2) w =
      five_wake_issued ((0+2) mod 6) (k+(0+2) div 6) (T-2) @ tail"
    using five_wake_issued_horizon[OF phase dec source two] by blast
  have phase_two: "((0+2) mod 6 :: nat) = 2" by simp
  have blocks: "k + (0+2) div 6 = k" by simp
  have at_two: "(five_point_two_word ^^ 2) w = five_wake_issued 2 k (T-2) @ tail"
    by (rule raw_two[unfolded phase_two blocks])
  have physical_four: "(reflected_physical_word 5 ^^ 4) w = (five_point_two_word ^^ 2) w"
    by (simp add: five_point_two_word_def numeral_eq_Suc funpow.simps comp_apply)
  have strip4: "strip 4 = 0" unfolding strip_def physical_four at_two
    by (simp add: five_wake_physical_zero_strip_def five_wake_issued_def
      five_wake_edge_def five_wake_word_def five_wake_A_def five_wake_L_def)
  have five: "5 \<le> 2*T" using horizon by arith
  have total: "(\<Sum>n<2*T. strip n) + 2 \<le> 2*T"
  proof (rule five_wake_two_zero_credits)
    fix n assume "n < 2*T"
    show "strip n \<le> 1" by (rule strip_bound)
  next
    show "strip 0 = 0" by (rule strip0)
  next
    show "strip 4 = 0" by (rule strip4)
  next
    show "5 \<le> 2*T" by (rule five)
  qed
  show "(\<Sum>n<2*T. strip n) + 2 \<le> 2*T" by (rule total)
  have subsum: "(\<Sum>n<j. strip n) \<le> (\<Sum>n<2*T. strip n)"
    by (rule sum_mono2) (use prefix in auto)
  show "5 \<le> (3 + 2*(2*T)) - (j + (\<Sum>n<j. strip n))"
    using total subsum prefix by arith
qed

lemma five_wake_edge_nonoverlap_step:
  fixes width extent zeros birth :: nat
  assumes separated: "2*extent \<le> width" and strip: "zeros+1 \<le> extent"
    and birth: "birth \<le> 1"
  shows "2*(extent-(zeros+1)) \<le> width-zeros+birth"
  using separated strip birth by arith

definition five_wake_physical_birth :: "nat list \<Rightarrow> nat" where
  "five_wake_physical_birth w =
    (if reflected_padded_source w 0 = 0 \<and> reflected_padded_source w 1 = 1 then 0 else 1)"

lemma five_wake_physical_width_strip_birth:
  assumes dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "int (length (reflected_physical_word 5 w)) = int (length w) -
    int (five_wake_physical_zero_strip w) + int (five_wake_physical_birth w)"
proof -
  note width = fringe_step_width[OF dec border]
  note strip = five_wake_border_zero_strip[OF border]
  show ?thesis using width strip
    by (cases "reflected_padded_source w 0 = 0";
        cases "reflected_padded_source w 1 = 1";
        simp add: five_point_trim_def five_wake_physical_birth_def; linarith)
qed

lemma five_wake_physical_nonoverlap_step:
  fixes w :: "nat list" and extent :: nat
  assumes dec: "reflected_decimal w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    and separated: "2*extent \<le> length w"
    and strip: "five_wake_physical_zero_strip w + 1 \<le> extent"
  shows "2*(extent-(five_wake_physical_zero_strip w+1)) \<le>
    length (reflected_physical_word 5 w)"
proof -
  let ?z = "five_wake_physical_zero_strip w"
  let ?b = "five_wake_physical_birth w"
  have birth: "?b \<le> 1" by (simp add: five_wake_physical_birth_def)
  have zeros: "?z \<le> length w" using separated strip by arith
  have cast: "int (length (reflected_physical_word 5 w)) = int (length w - ?z + ?b)"
    using five_wake_physical_width_strip_birth[OF dec border] zeros
    by (simp add: of_nat_diff)
  have width: "length (reflected_physical_word 5 w) = length w - ?z + ?b"
    using cast by simp
  show ?thesis unfolding width
    by (rule five_wake_edge_nonoverlap_step[OF separated strip birth])
qed

text \<open>The high face is indexed from the physical most-significant end.
The zero-extended face retains its order; the intermediate trim shifts all
three inputs and is determined by the actual first two high digits.  This is
one source action, not a claim that its high face returns.\<close>

theorem five_physical_high_face_action:
  fixes w :: "nat list" and i :: int and u :: nat
  assumes dec: "reflected_decimal w"
    and canonical: "reflected_trim_high w = w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
  defines "u \<equiv> five_point_trim
    (reflected_padded_source (reflected_physical_word 5 w) 0)
    (reflected_padded_source (reflected_physical_word 5 w) 1)"
  shows "fringe_cell (rev (five_point_two_word w)) i =
    five_point_stencil (fringe_cell (rev w) (i+int u))
      (fringe_cell (rev w) (i+int u-1))
      (fringe_cell (rev w) (i+int u-2))"
    "u = five_point_trim (5 * (fringe_cell (rev w) 0 mod 2))
      (5 * (fringe_cell (rev w) 1 mod 2) + fringe_cell (rev w) 0 div 2)"
proof -
  let ?middle = "reflected_physical_word 5 w"
  let ?next = "five_point_two_word w"
  let ?s = "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1)"
  have image: "five_point_image (decimal_lsd_value w)"
    by (rule five_wake_border_image[OF dec border])
  have mid_dec: "reflected_decimal ?middle" by (rule five_point_physical_decimal[OF dec])
  have mid_image: "five_point_image (decimal_lsd_value ?middle)"
    by (rule fringe_image_step[OF dec canonical image])
  have mid_border: "five_point_border (reflected_padded_source ?middle 0) (reflected_padded_source ?middle 1)"
    by (rule fringe_image_border[OF mid_dec mid_image])
  have first: "int (length ?middle) = int (length w) + 1 - int ?s"
    by (rule fringe_step_width[OF dec border])
  have second: "int (length ?next) = int (length ?middle) + 1 - int u"
    using fringe_step_width[OF mid_dec mid_border] by (simp only: five_point_two_word_def u_def)
  have width: "int (length ?next) = int (length w) + 2 - int ?s - int u"
    using first second by linarith
  let ?j = "int (length ?next)-1-i"
  have pos1: "?j + int ?s - 2 = int (length w)-1-(i+int u)" using width by linarith
  have pos2: "?j + int ?s - 1 = int (length w)-1-(i+int u-1)" using width by linarith
  have pos3: "?j + int ?s = int (length w)-1-(i+int u-2)" using width by linarith
  have rev1: "fringe_cell w (int (length w)-1-(i+int u)) = fringe_cell (rev w) (i+int u)"
    by (rule sym, rule fringe_cell_reversal)
  have rev2: "fringe_cell w (int (length w)-1-(i+int u-1)) = fringe_cell (rev w) (i+int u-1)"
    by (rule sym, rule fringe_cell_reversal)
  have rev3: "fringe_cell w (int (length w)-1-(i+int u-2)) = fringe_cell (rev w) (i+int u-2)"
    by (rule sym, rule fringe_cell_reversal)
  have target: "fringe_cell (rev ?next) i = fringe_cell ?next ?j"
    by (rule fringe_cell_reversal)
  note action = fringe_two_word[OF dec border refl, where j="?j"]
  show "fringe_cell (rev ?next) i =
      five_point_stencil (fringe_cell (rev w) (i+int u))
        (fringe_cell (rev w) (i+int u-1)) (fringe_cell (rev w) (i+int u-2))"
    by (subst target, subst action, subst pos1, subst pos2, subst pos3)
       (simp only: rev1 rev2 rev3)
  have outside: "fringe_cell w (int (length w)) = 0" by (rule fringe_cell_outside) simp
  have high0: "fringe_cell w (int (length w)-1) = fringe_cell (rev w) 0"
    using fringe_cell_reversal[where w=w and j=0] by simp
  have high1: "fringe_cell w (int (length w)-1-1) = fringe_cell (rev w) 1"
    using fringe_cell_reversal[where w=w and j=1] by simp
  have middle0: "fringe_cell ?middle 0 = reflected_padded_source ?middle 0"
    by (simp add: fringe_cell_def)
  have middle1: "fringe_cell ?middle 1 = reflected_padded_source ?middle 1"
    by (simp add: fringe_cell_def)
  have raw0: "fringe_cell ?middle 0 =
      5 * (fringe_cell w (int (length w)-1) mod 2) + fringe_cell w (int (length w)) div 2"
    using fringe_step_five[OF dec, of 0] by simp
  have raw1: "fringe_cell ?middle 1 =
      5 * (fringe_cell w (int (length w)-1-1) mod 2) + fringe_cell w (int (length w)-1) div 2"
    using fringe_step_five[OF dec, of 1] by simp
  have mid0: "reflected_padded_source ?middle 0 = 5 * (fringe_cell (rev w) 0 mod 2)"
    using raw0 middle0 high0 outside by simp
  have mid1: "reflected_padded_source ?middle 1 =
      5 * (fringe_cell (rev w) 1 mod 2) + fringe_cell (rev w) 0 div 2"
    using raw1 middle1 high0 high1 by simp
  show "u = five_point_trim (5 * (fringe_cell (rev w) 0 mod 2))
      (5 * (fringe_cell (rev w) 1 mod 2) + fringe_cell (rev w) 0 div 2)"
    by (simp only: u_def mid0 mid1)
qed

corollary five_issued_wake_high_face_action:
  fixes w suffix :: "nat list" and p k h :: nat and i :: int
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and phase: "p < 6" and source: "w = five_wake_issued p k (Suc h) @ suffix"
  defines "u \<equiv> five_point_trim
    (reflected_padded_source (reflected_physical_word 5 w) 0)
    (reflected_padded_source (reflected_physical_word 5 w) 1)"
  shows "fringe_cell (rev (five_point_two_word w)) i =
    five_point_stencil (fringe_cell (rev w) (i+int u))
      (fringe_cell (rev w) (i+int u-1))
      (fringe_cell (rev w) (i+int u-2))"
    "u = five_point_trim (5 * (fringe_cell (rev w) 0 mod 2))
      (5 * (fringe_cell (rev w) 1 mod 2) + fringe_cell (rev w) 0 div 2)"
proof -
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF phase source] by blast
  note action = five_physical_high_face_action[OF dec canonical border, folded u_def]
  show "fringe_cell (rev (five_point_two_word w)) i =
      five_point_stencil (fringe_cell (rev w) (i+int u))
        (fringe_cell (rev w) (i+int u-1))
        (fringe_cell (rev w) (i+int u-2))" by (rule action(1))
  show "u = five_point_trim (5 * (fringe_cell (rev w) 0 mod 2))
      (5 * (fringe_cell (rev w) 1 mod 2) + fringe_cell (rev w) 0 div 2)"
    by (rule action(2))
qed

text \<open>The source high face carries its own trim.  Composition keeps the
chronological order of these nonlinear stencil actions; no return or period
is assumed.\<close>

definition five_high_physical_face :: "nat list \<Rightarrow> int \<Rightarrow> nat" where
  "five_high_physical_face w = fringe_cell (rev w)"

definition five_high_face_trim :: "(int \<Rightarrow> nat) \<Rightarrow> nat" where
  "five_high_face_trim H = five_point_trim (5*(H 0 mod 2)) (5*(H 1 mod 2) + H 0 div 2)"

definition five_high_face_step :: "(int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "five_high_face_step H i =
    (let u = int (five_high_face_trim H) in
      five_point_stencil (H (i+u)) (H (i+u-1)) (H (i+u-2)))"

lemma five_high_face_step_physical:
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
  shows "five_high_physical_face (five_point_two_word w) = five_high_face_step (five_high_physical_face w)"
proof (rule ext)
  fix i :: int
  note action = five_physical_high_face_action[OF dec canonical border]
  have trim: "five_point_trim
      (reflected_padded_source (reflected_physical_word 5 w) 0)
      (reflected_padded_source (reflected_physical_word 5 w) 1) =
      five_high_face_trim (five_high_physical_face w)"
    using action(2) by (simp only: five_high_face_trim_def five_high_physical_face_def)
  show "five_high_physical_face (five_point_two_word w) i =
      five_high_face_step (five_high_physical_face w) i"
    using action(1)[where i=i] unfolding trim
    by (simp only: five_high_physical_face_def five_high_face_step_def Let_def)
qed

theorem five_high_face_iterate_physical:
  fixes w :: "nat list" and n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and image: "five_point_image (decimal_lsd_value w)"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) =
    (five_high_face_step ^^ n) (five_high_physical_face w)"
proof -
  have physical: "reflected_decimal ((five_point_two_word ^^ n) w) \<and>
      reflected_trim_high ((five_point_two_word ^^ n) w) = ((five_point_two_word ^^ n) w) \<and>
      five_point_image (decimal_lsd_value ((five_point_two_word ^^ n) w))" for n :: nat
  proof (induction n)
    case 0 show ?case using dec canonical image by simp
  next
    case (Suc n)
    have d: "reflected_decimal ((five_point_two_word ^^ n) w)"
      and c: "reflected_trim_high ((five_point_two_word ^^ n) w) = ((five_point_two_word ^^ n) w)"
      and g: "five_point_image (decimal_lsd_value ((five_point_two_word ^^ n) w))"
      using Suc.IH by blast+
    show ?case using five_point_two_decimal[OF d] five_point_two_canonical
      five_point_two_image[OF d c g] by (simp only: funpow.simps comp_apply)
  qed
  show ?thesis
  proof (induction n)
    case 0 show ?case by simp
  next
    case (Suc n)
    have d: "reflected_decimal ((five_point_two_word ^^ n) w)"
      and c: "reflected_trim_high ((five_point_two_word ^^ n) w) = ((five_point_two_word ^^ n) w)"
      and g: "five_point_image (decimal_lsd_value ((five_point_two_word ^^ n) w))"
      using physical[of n] by blast+
    have border: "five_point_border
        (reflected_padded_source ((five_point_two_word ^^ n) w) 0)
        (reflected_padded_source ((five_point_two_word ^^ n) w) 1)"
      by (rule fringe_image_border[OF d g])
    show ?case using five_high_face_step_physical[OF d c border] Suc.IH
      by (simp only: funpow.simps comp_apply)
  qed
qed

theorem five_wake_composite_source_faces:
  fixes w suffix :: "nat list" and k T n :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n \<le> T"
  shows "five_high_physical_face ((five_point_two_word ^^ n) w) =
      (five_high_face_step ^^ n) (five_high_physical_face w)"
    "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
proof -
  have phase: "(0::nat) < 6" by simp
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF phase source] by blast
  have image: "five_point_image (decimal_lsd_value w)"
    by (rule five_wake_border_image[OF dec border])
  show "five_high_physical_face ((five_point_two_word ^^ n) w) =
      (five_high_face_step ^^ n) (five_high_physical_face w)"
    by (rule five_high_face_iterate_physical[OF dec canonical image])
  show "\<exists>tail. (five_point_two_word ^^ n) w =
      five_wake_issued (n mod 6) (k+n div 6) (T-n) @ tail"
    using five_wake_issued_horizon[OF phase dec source time] by simp
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat n five_wake_clear_effect)"
    by (rule five_wake_clear_admitted_prefix[OF order_refl time])
qed

corollary five_wake_high_temporal_seam:
  fixes w suffix :: "nat list" and k T n m :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k T @ suffix" and time: "n+m \<le> T"
  shows "five_high_physical_face ((five_point_two_word ^^ (n+m)) w) =
      (five_high_face_step ^^ m) (five_high_physical_face ((five_point_two_word ^^ n) w))"
    "\<exists>tail. (five_point_two_word ^^ (n+m)) w =
      five_wake_issued ((n+m) mod 6) (k+(n+m) div 6) (T-(n+m)) @ tail"
    "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat (n+m) five_wake_clear_effect)"
proof -
  have before: "n \<le> T" using time by arith
  note first = five_wake_composite_source_faces[OF dec canonical source before]
  note joined = five_wake_composite_source_faces[OF dec canonical source time]
  have compose: "(five_high_face_step ^^ (n+m)) (five_high_physical_face w) =
      (five_high_face_step ^^ m) ((five_high_face_step ^^ n) (five_high_physical_face w))"
    by (simp only: add.commute[of n m] funpow_add comp_apply)
  show "five_high_physical_face ((five_point_two_word ^^ (n+m)) w) =
      (five_high_face_step ^^ m) (five_high_physical_face ((five_point_two_word ^^ n) w))"
    using joined(1) compose first(1) by simp
  show "\<exists>tail. (five_point_two_word ^^ (n+m)) w =
      five_wake_issued ((n+m) mod 6) (k+(n+m) div 6) (T-(n+m)) @ tail"
    by (rule joined(2))
  show "0 \<le> int (2*T+1) - 1 + blank_minimum (blank_ledger_repeat (n+m) five_wake_clear_effect)"
    by (rule joined(3))
qed

text \<open>A six-pair wake return is a reblocking, not an exact physical
state return.  The newly inserted wake has digit 2 where the original
source still has a clear 3.  The width/high-face pair therefore cannot be
reissued unchanged.\<close>

theorem five_wake_six_pair_not_exact_high_return:
  fixes w suffix :: "nat list" and k h :: nat
  assumes dec: "reflected_decimal w" and canonical: "reflected_trim_high w = w"
    and source: "w = five_wake_issued 0 k h @ suffix" and budget: "6 \<le> h"
  shows "length ((five_point_two_word ^^ 6) w) \<noteq> length w \<or>
    (five_high_face_step ^^ 6) (five_high_physical_face w) \<noteq> five_high_physical_face w"
proof -
  let ?P = "five_wake_edge 0 @ concat (replicate k five_wake_word)"
  let ?pos = "length ?P + 1"
  let ?next = "(five_point_two_word ^^ 6) w"
  have blocks: "concat (replicate (Suc k) five_wake_word) =
      concat (replicate k five_wake_word) @ five_wake_word"
    by (induction k) (simp_all add: append_assoc)
  have initial: "w = ?P @ (replicate (2*h+1) 3 @ suffix)"
    using source by (simp only: five_wake_issued_def append_assoc)
  obtain tail where returned: "?next = five_wake_issued 0 (Suc k) (h-6) @ tail"
    using five_wake_six_pair_source_reissue[OF dec source budget] by blast
  have final: "?next = ?P @ (five_wake_word @ replicate (2*(h-6)+1) 3 @ tail)"
    using returned by (simp only: five_wake_issued_def blocks append_assoc)
  have one: "1 < 2*h+1" using budget by arith
  have initial_digit: "w ! ?pos = 3"
    using initial one by (simp add: nth_append)
  have final_digit: "?next ! ?pos = 2"
    using final by (simp add: nth_append five_wake_word_def five_wake_A_def five_wake_L_def)
  have position: "?pos < length w" using initial one by simp
  have phase: "(0::nat) < 6" by simp
  have border: "five_point_border (reflected_padded_source w 0) (reflected_padded_source w 1)"
    using five_wake_issued_border_trim[OF phase source] by blast
  have image: "five_point_image (decimal_lsd_value w)"
    by (rule five_wake_border_image[OF dec border])
  have action: "five_high_physical_face ?next = (five_high_face_step ^^ 6) (five_high_physical_face w)"
    by (rule five_high_face_iterate_physical[OF dec canonical image])
  show ?thesis
  proof (cases "length ?next = length w")
    case False then show ?thesis by simp
  next
    case True
    let ?i = "int (length w) - 1 - int ?pos"
    have coord: "int (length w) - 1 - ?i = int ?pos" by arith
    have original: "five_high_physical_face w ?i = 3"
      unfolding five_high_physical_face_def fringe_cell_reversal coord
      by (simp only: fringe_cell_nat reflected_padded_source_def position if_True initial_digit)
    have changed: "five_high_physical_face ?next ?i = 2"
      unfolding five_high_physical_face_def fringe_cell_reversal True coord
      by (simp only: fringe_cell_nat reflected_padded_source_def True position if_True final_digit)
    have different: "five_high_physical_face ?next \<noteq> five_high_physical_face w"
    proof
      assume eq: "five_high_physical_face ?next = five_high_physical_face w"
      have "(2::nat) = 3"
        by (rule trans[OF changed[symmetric] trans[OF fun_cong[OF eq, of ?i] original]])
      then show False by simp
    qed
    show ?thesis using different action by simp
  qed
qed

ML \<open>
  val checked = @{thms five_wake_six_pair_source_reissue five_wake_second_lap_high_face
    five_wake_border_zero_strip five_wake_two_zero_credits
    five_wake_source_halo_contraction five_wake_edge_nonoverlap_step
    five_wake_physical_width_strip_birth five_wake_physical_nonoverlap_step
    five_physical_high_face_action five_issued_wake_high_face_action
    five_high_face_step_physical five_high_face_iterate_physical five_wake_composite_source_faces
    five_wake_high_temporal_seam five_wake_six_pair_not_exact_high_return};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "five-reversal wake high reissue used an oracle";
\<close>

end
