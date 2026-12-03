theory XOR_Reverse_Octal_Padded
  imports XOR_Reverse_Octal
begin

text \<open>The paired fixed-width action rotates the three source bits associated
with one high-side position.  The high digit has no middle bit when the
padded source guard holds.\<close>

text \<open>One physical multiplication cell emits its three bits using the
actual incoming carry and exports the high bit of its input digit.\<close>

lemma xor_oct_double_cell:
  fixes x d c :: nat
  assumes "x < 8" "d < 8" "c < 2"
  shows "(2 * d + c) div 8 = d div 4"
    and "bit (x XOR ((2 * d + c) mod 8)) 0 = (bit x 0 \<noteq> (c = 1))"
    and "bit (x XOR ((2 * d + c) mod 8)) 1 = (bit x 1 \<noteq> bit d 0)"
    and "bit (x XOR ((2 * d + c) mod 8)) 2 = (bit x 2 \<noteq> bit d 1)"
proof -
  have digits: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7"
    using assms by presburger
  have carries: "c = 0 \<or> c = 1" using assms by presburger
  show "(2 * d + c) div 8 = d div 4" using digits carries by (elim disjE; simp)
  show "bit (x XOR ((2 * d + c) mod 8)) 0 = (bit x 0 \<noteq> (c = 1))"
    using digits carries by (simp only: bit_xor_iff; elim disjE; simp add: bit_0)
  show "bit (x XOR ((2 * d + c) mod 8)) 1 = (bit x 1 \<noteq> bit d 0)"
    using digits carries by (simp only: bit_xor_iff; elim disjE; simp add: bit_0)
  show "bit (x XOR ((2 * d + c) mod 8)) 2 = (bit x 2 \<noteq> bit d 1)"
    using digits carries by (simp only: bit_xor_iff; elim disjE; simp add: bit_0)
qed

lemma xor_oct_three_bits_determine_digit:
  fixes x y :: nat
  assumes "x < 8" "y < 8" "bit x 0 = bit y 0" "bit x 1 = bit y 1"
    "bit x 2 = bit y 2"
  shows "x = y"
proof -
  have xs: "x = 0 \<or> x = 1 \<or> x = 2 \<or> x = 3 \<or> x = 4 \<or> x = 5 \<or> x = 6 \<or> x = 7"
    using assms by presburger
  have ys: "y = 0 \<or> y = 1 \<or> y = 2 \<or> y = 3 \<or> y = 4 \<or> y = 5 \<or> y = 6 \<or> y = 7"
    using assms by presburger
  show ?thesis using xs ys assms by (elim disjE; simp_all add: bit_0)
qed

lemma xor_oct_nonzero_high_digit_width:
  assumes "d \<noteq> 0"
  shows "length (xor_oct_trim (ds @ [d])) = Suc (length ds)"
  using assms by (simp add: xor_oct_trim_def)

definition xor_oct_padded_step :: "int \<Rightarrow> xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_padded_step w p = (case p of (a,b,c) \<Rightarrow>
    ((\<lambda>i. a i \<noteq> c (w - 2 - i)),
     (\<lambda>i. b i \<noteq> a (w - 1 - i)),
     (\<lambda>i. c i \<noteq> b (w - 1 - i))))"

definition xor_oct_word_planes :: "(int \<Rightarrow> nat) \<Rightarrow> xor_oct_triple" where
  "xor_oct_word_planes d = ((\<lambda>i. bit (d i) 0), (\<lambda>i. bit (d i) 1),
    (\<lambda>i. bit (d i) 2))"

definition xor_oct_physical_cell :: "int \<Rightarrow> (int \<Rightarrow> nat) \<Rightarrow> int \<Rightarrow> nat" where
  "xor_oct_physical_cell w d i = d i XOR
    ((2 * d (w - 1 - i) + d (w - 2 - i) div 4) mod 8)"

lemma xor_oct_high_bit_is_carry:
  fixes d :: nat
  assumes "d < 8"
  shows "d div 4 < 2" "(d div 4 = 1) = bit d 2"
proof -
  have cases: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7"
    using assms by presburger
  show "d div 4 < 2" using cases by (elim disjE; simp)
  show "(d div 4 = 1) = bit d 2" using cases by (elim disjE; simp add: bit_0)
qed

lemma xor_oct_physical_cell_planes:
  assumes "\<And>i. d i < 8"
  shows "xor_oct_word_planes (xor_oct_physical_cell w d) =
    xor_oct_padded_step w (xor_oct_word_planes d)"
proof -
  have carry: "\<And>i. d (w - 2 - i) div 4 < 2"
    using xor_oct_high_bit_is_carry(1) assms by blast
  have carry_bit: "\<And>i. (d (w - 2 - i) div 4 = 1) = bit (d (w - 2 - i)) 2"
    using xor_oct_high_bit_is_carry(2) assms by blast
  have b0: "\<And>i. bit (xor_oct_physical_cell w d i) 0 =
      (bit (d i) 0 \<noteq> bit (d (w - 2 - i)) 2)"
    using xor_oct_double_cell(2)[OF assms assms carry] carry_bit
    by (simp add: xor_oct_physical_cell_def)
  have b1: "\<And>i. bit (xor_oct_physical_cell w d i) 1 =
      (bit (d i) 1 \<noteq> bit (d (w - 1 - i)) 0)"
    using xor_oct_double_cell(3)[OF assms assms carry]
    by (simp add: xor_oct_physical_cell_def)
  have b2: "\<And>i. bit (xor_oct_physical_cell w d i) 2 =
      (bit (d i) 2 \<noteq> bit (d (w - 1 - i)) 1)"
    using xor_oct_double_cell(4)[OF assms assms carry]
    by (simp add: xor_oct_physical_cell_def)
  show ?thesis by (simp only: xor_oct_word_planes_def xor_oct_padded_step_def
      case_prod_conv prod.inject fun_eq_iff b0 b1 b2; simp)
qed

lemma xor_oct_padded_pair:
  "xor_oct_padded_step w (xor_oct_padded_step w (a,b,c)) =
    ((\<lambda>i. a i \<noteq> b (i + 1)), (\<lambda>i. b i \<noteq> c (i - 1)),
      (\<lambda>i. c i \<noteq> a i))"
  by (simp add: xor_oct_padded_step_def fun_eq_iff algebra_simps; blast)

lemma xor_oct_physical_cell_bound:
  assumes "\<And>i. d i < 8"
  shows "xor_oct_physical_cell w d i < 8"
  unfolding xor_oct_physical_cell_def
  by (rule xor_oct_digit_bound[OF assms]) simp

lemma xor_oct_physical_pair_planes:
  assumes "\<And>i. d i < 8"
  shows "xor_oct_word_planes (xor_oct_physical_cell w (xor_oct_physical_cell w d)) =
    xor_oct_padded_step w (xor_oct_padded_step w (xor_oct_word_planes d))"
proof -
  have bound: "\<And>i. xor_oct_physical_cell w d i < 8"
    by (rule xor_oct_physical_cell_bound[OF assms])
  show ?thesis using xor_oct_physical_cell_planes[OF bound]
      xor_oct_physical_cell_planes[OF assms] by simp
qed

definition xor_oct_padded_pairs :: "int \<Rightarrow> xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_padded_pairs w p = xor_oct_padded_step w (xor_oct_padded_step w p)"

lemma xor_oct_padded_pairs_four:
  "xor_oct_padded_pairs w (xor_oct_padded_pairs w (xor_oct_padded_pairs w
    (xor_oct_padded_pairs w (a,b,c)))) = xor_oct_padded_pairs w (a,b,c)"
  by (simp add: xor_oct_padded_pairs_def xor_oct_padded_pair fun_eq_iff algebra_simps; blast)

lemma xor_oct_padded_head_source_guard:
  fixes x y :: nat
  assumes "x < 8" "x > 0" "\<not> bit x 1" "\<not> (x = 5 \<and> bit y 1)"
  shows "(bit x 0 \<or> bit x 2) \<and> \<not> (bit x 0 \<and> bit x 2 \<and> bit y 1)"
proof -
  have digits: "x = 1 \<or> x = 2 \<or> x = 3 \<or> x = 4 \<or> x = 5 \<or> x = 6 \<or> x = 7"
    using assms by presburger
  show ?thesis using digits assms by (elim disjE; simp add: bit_0)
qed

lemma xor_oct_padded_pair_head:
  assumes "a 0 \<or> c 0" "\<not> (a 0 \<and> c 0 \<and> b 1)"
  shows "(fst (xor_oct_padded_pairs w (a,b,c)) 0 \<or>
          snd (snd (xor_oct_padded_pairs w (a,b,c))) 0) \<and>
         (fst (xor_oct_padded_pairs w (xor_oct_padded_pairs w (a,b,c))) 0 \<or>
          snd (snd (xor_oct_padded_pairs w (xor_oct_padded_pairs w (a,b,c)))) 0) \<and>
         (fst (xor_oct_padded_pairs w (xor_oct_padded_pairs w
          (xor_oct_padded_pairs w (a,b,c)))) 0 \<or>
          snd (snd (xor_oct_padded_pairs w (xor_oct_padded_pairs w
          (xor_oct_padded_pairs w (a,b,c))))) 0)"
  using assms by (auto simp: xor_oct_padded_pairs_def xor_oct_padded_pair; blast)

definition xor_oct_zero_at :: "xor_oct_triple \<Rightarrow> int \<Rightarrow> bool" where
  "xor_oct_zero_at p i \<longleftrightarrow> (case p of (a,b,c) \<Rightarrow> \<not> a i \<and> \<not> b i \<and> \<not> c i)"

lemma xor_oct_padded_pair_zero_fringe:
  assumes "xor_oct_zero_at (a,b,c) (i - 1)"
    "xor_oct_zero_at (a,b,c) i" "xor_oct_zero_at (a,b,c) (i + 1)"
  shows "xor_oct_zero_at (xor_oct_padded_step w (xor_oct_padded_step w (a,b,c))) i"
  using assms by (simp add: xor_oct_padded_pair xor_oct_zero_at_def)

lemma xor_oct_padded_odd_zero_fringe:
  assumes "xor_oct_zero_at (a,b,c) i"
    "xor_oct_zero_at (a,b,c) (w - 1 - i)"
    "xor_oct_zero_at (a,b,c) (w - 2 - i)"
  shows "xor_oct_zero_at (xor_oct_padded_step w (a,b,c)) i"
  using assms by (simp add: xor_oct_padded_step_def xor_oct_zero_at_def)

lemma xor_oct_padded_pair_right_support:
  assumes cut: "\<And>j. j \<ge> m \<Longrightarrow> xor_oct_zero_at (a,b,c) j"
    and position: "i \<ge> m + 1"
  shows "xor_oct_zero_at (xor_oct_padded_pairs w (a,b,c)) i"
proof -
  have "xor_oct_zero_at (a,b,c) (i - 1)"
    "xor_oct_zero_at (a,b,c) i" "xor_oct_zero_at (a,b,c) (i + 1)"
    using cut position by (auto intro: cut)
  then show ?thesis
    by (simp add: xor_oct_padded_pairs_def xor_oct_padded_pair_zero_fringe)
qed

lemma xor_oct_padded_pair_left_support:
  assumes left: "\<And>j. j < 0 \<Longrightarrow> xor_oct_zero_at (a,b,c) j"
    and head: "\<not> b 0"
  shows "xor_oct_zero_at (xor_oct_padded_pairs w (a,b,c)) (- 1)"
    and "xor_oct_zero_at (xor_oct_padded_pairs w (a,b,c)) (- 2)"
proof -
  have zeroes: "xor_oct_zero_at (a,b,c) (- 1)" "xor_oct_zero_at (a,b,c) (- 2)"
    "xor_oct_zero_at (a,b,c) (- 3)" using left by auto
  show "xor_oct_zero_at (xor_oct_padded_pairs w (a,b,c)) (- 1)"
    using zeroes head by (simp add: xor_oct_padded_pairs_def xor_oct_padded_pair xor_oct_zero_at_def)
  show "xor_oct_zero_at (xor_oct_padded_pairs w (a,b,c)) (- 2)"
    using zeroes by (simp add: xor_oct_padded_pairs_def xor_oct_padded_pair xor_oct_zero_at_def)
qed

lemma xor_oct_padded_odd_no_overflow:
  assumes cut: "\<And>j. j \<ge> m \<Longrightarrow> xor_oct_zero_at (a,b,c) j"
    and width: "w \<ge> m + 1"
    and left: "xor_oct_zero_at (a,b,c) (- 1)" "xor_oct_zero_at (a,b,c) (- 2)"
  shows "xor_oct_zero_at (xor_oct_padded_step w (a,b,c)) (- 1)"
    and "xor_oct_zero_at (xor_oct_padded_step w (a,b,c)) w"
proof -
  have right: "xor_oct_zero_at (a,b,c) w" "xor_oct_zero_at (a,b,c) (w - 1)"
    using cut width by (auto intro: cut)
  show "xor_oct_zero_at (xor_oct_padded_step w (a,b,c)) (- 1)"
    using left right by (simp add: xor_oct_padded_step_def xor_oct_zero_at_def)
  show "xor_oct_zero_at (xor_oct_padded_step w (a,b,c)) w"
    using left right by (simp add: xor_oct_padded_step_def xor_oct_zero_at_def)
qed

text \<open>
Without the fixed-width head guard, the paired rotor may issue one new
leading bit.  Its other two bits vanish, so the physical successor has
at most one added octal digit. The ordinary trim law then selects its
new reflection origin after discarding all leading zeroes.
\<close>

lemma xor_oct_padded_pair_birth_bits:
  assumes "xor_oct_zero_at (a,b,c) (- 1)"
    "xor_oct_zero_at (a,b,c) (- 2)"
    "xor_oct_zero_at (a,b,c) (- 3)"
  shows "fst (xor_oct_padded_pairs w (a,b,c)) (- 1) = b 0"
    and "fst (snd (xor_oct_padded_pairs w (a,b,c))) (- 1) = False"
    and "snd (snd (xor_oct_padded_pairs w (a,b,c))) (- 1) = False"
    and "xor_oct_zero_at (xor_oct_padded_pairs w (a,b,c)) (- 2)"
  using assms by (simp_all add: xor_oct_padded_pairs_def xor_oct_padded_pair xor_oct_zero_at_def)

lemma xor_oct_padded_first_step_head:
  assumes "xor_oct_zero_at (a,b,c) (w - 1)"
    "xor_oct_zero_at (a,b,c) (w - 2)"
  shows "fst (xor_oct_padded_step w (a,b,c)) 0 = a 0"
    and "fst (snd (xor_oct_padded_step w (a,b,c))) 0 = b 0"
    and "snd (snd (xor_oct_padded_step w (a,b,c))) 0 = c 0"
  using assms by (simp_all add: xor_oct_padded_step_def xor_oct_zero_at_def)

definition xor_oct_pair_rotor :: "bool \<times> bool \<times> bool \<Rightarrow> bool \<times> bool \<times> bool" where
  "xor_oct_pair_rotor p = (case p of (a,c,b) \<Rightarrow> (a \<noteq> b, c \<noteq> a, b \<noteq> c))"

lemma xor_oct_pair_rotor_four:
  "xor_oct_pair_rotor (xor_oct_pair_rotor (xor_oct_pair_rotor (xor_oct_pair_rotor p))) =
   xor_oct_pair_rotor p"
  by (cases p; auto simp: xor_oct_pair_rotor_def split: prod.splits)

lemma xor_oct_pair_rotor_head:
  assumes "a \<or> c" "\<not> (a \<and> c \<and> b)"
  shows "fst (xor_oct_pair_rotor (a,c,b)) \<or> fst (snd (xor_oct_pair_rotor (a,c,b)))"
    and "fst (xor_oct_pair_rotor (xor_oct_pair_rotor (a,c,b))) \<or>
      fst (snd (xor_oct_pair_rotor (xor_oct_pair_rotor (a,c,b))))"
    and "fst (xor_oct_pair_rotor (xor_oct_pair_rotor (xor_oct_pair_rotor (a,c,b)))) \<or>
      fst (snd (xor_oct_pair_rotor (xor_oct_pair_rotor (xor_oct_pair_rotor (a,c,b)))))"
  using assms by (auto simp: xor_oct_pair_rotor_def)

ML \<open>
  val checked = @{thms xor_oct_double_cell xor_oct_three_bits_determine_digit
    xor_oct_nonzero_high_digit_width xor_oct_physical_cell_planes
    xor_oct_physical_cell_bound xor_oct_physical_pair_planes xor_oct_padded_pair xor_oct_padded_pairs_four
    xor_oct_padded_head_source_guard
    xor_oct_padded_pair_head
    xor_oct_padded_pair_zero_fringe
    xor_oct_padded_odd_zero_fringe xor_oct_padded_pair_right_support
    xor_oct_padded_pair_left_support
    xor_oct_padded_odd_no_overflow xor_oct_padded_pair_birth_bits xor_oct_padded_first_step_head
    xor_oct_pair_rotor_four xor_oct_pair_rotor_head};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Padded rotor depends on an untrusted proof";
\<close>

end
