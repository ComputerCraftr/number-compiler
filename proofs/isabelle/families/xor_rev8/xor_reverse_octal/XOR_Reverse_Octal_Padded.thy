theory XOR_Reverse_Octal_Padded
  imports XOR_Reverse_Octal
begin

text \<open>The paired fixed-width action rotates the three source bits associated
with one high-side position.  The high digit has no middle bit when the
padded source guard holds.\<close>

definition xor_oct_padded_step :: "int \<Rightarrow> xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_padded_step w p = (case p of (a,b,c) \<Rightarrow>
    ((\<lambda>i. a i \<noteq> c (w - 2 - i)),
     (\<lambda>i. b i \<noteq> a (w - 1 - i)),
     (\<lambda>i. c i \<noteq> b (w - 1 - i))))"

lemma xor_oct_padded_pair:
  "xor_oct_padded_step w (xor_oct_padded_step w (a,b,c)) =
    ((\<lambda>i. a i \<noteq> b (i + 1)), (\<lambda>i. b i \<noteq> c (i - 1)),
      (\<lambda>i. c i \<noteq> a i))"
  by (simp add: xor_oct_padded_step_def fun_eq_iff algebra_simps; blast)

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
  val checked = @{thms xor_oct_padded_pair xor_oct_padded_pair_zero_fringe
    xor_oct_padded_odd_zero_fringe xor_oct_pair_rotor_four xor_oct_pair_rotor_head};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Padded rotor depends on an untrusted proof";
\<close>

end
