theory XOR_Reverse_Octal
  imports Main
begin

unbundle bit_operations_syntax

text \<open>
Octal words are represented by three Boolean bitplanes indexed from the
least significant column. The Laurent index also allows the virtual source
used by the dyadic seam identity. Shift and reflected sheets are exact
functions, so these identities do not depend on a machine word width.
\<close>

type_synonym xor_oct_plane = "int \<Rightarrow> bool"
type_synonym xor_oct_triple = "xor_oct_plane * xor_oct_plane \<times> xor_oct_plane"

definition xor_oct_shift :: "xor_oct_plane \<Rightarrow> xor_oct_plane" where
  "xor_oct_shift a = (\<lambda>i. a (i - 1))"

definition xor_oct_sum :: "xor_oct_triple \<Rightarrow> xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_sum p q = (case p of (a,b,c) \<Rightarrow> case q of (d,e,f) \<Rightarrow>
      ((\<lambda>i. a i \<noteq> d i), (\<lambda>i. b i \<noteq> e i), (\<lambda>i. c i \<noteq> f i)))"

definition xor_oct_z :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_z p = (case p of (a,b,c) \<Rightarrow> (xor_oct_shift a, xor_oct_shift b, xor_oct_shift c))"

definition xor_oct_m :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_m p = (case p of (a,b,c) \<Rightarrow> (xor_oct_shift c, a, b))"

definition xor_oct_n :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_n p = (case p of (a,b,c) \<Rightarrow> (c, xor_oct_shift a, xor_oct_shift b))"

definition xor_oct_d :: "xor_oct_triple \<Rightarrow> xor_oct_triple" where
  "xor_oct_d p = xor_oct_m (xor_oct_n p)"

definition xor_oct_invariant :: "xor_oct_triple \<Rightarrow> bool" where
  "xor_oct_invariant p \<longleftrightarrow> (case p of (a,b,c) \<Rightarrow>
     (\<forall>i. (a i \<noteq> c i) = xor_oct_shift b i))"

definition xor_oct_step :: "xor_oct_triple * xor_oct_triple \<Rightarrow> xor_oct_triple \<times> xor_oct_triple" where
  "xor_oct_step s = (case s of (p,q) \<Rightarrow>
    (xor_oct_sum p (xor_oct_m q), xor_oct_sum (xor_oct_n p) (xor_oct_z q)))"

lemma xor_oct_rotor_cubic:
  "xor_oct_d (xor_oct_d (xor_oct_d p)) = xor_oct_z (xor_oct_z (xor_oct_z p))"
  by (cases p; auto simp: xor_oct_d_def xor_oct_m_def xor_oct_n_def xor_oct_z_def
       xor_oct_shift_def fun_eq_iff)

lemma xor_oct_sector_components:
  fixes a b c :: xor_oct_plane
  assumes relation: "\<And>i. (a i \<noteq> c i) = b (i - 1)"
  shows "xor_oct_sum (xor_oct_sum (xor_oct_d (xor_oct_d (a,b,c)))
      (xor_oct_z (xor_oct_d (a,b,c)))) (xor_oct_z (xor_oct_z (a,b,c))) =
      ((\<lambda>_. False), (\<lambda>_. False), (\<lambda>_. False))"
proof -
  have rep: "a = (\<lambda>i. b (i - 1) \<noteq> c i)"
    using relation by (intro ext) blast
  show ?thesis
    by (simp add: rep xor_oct_d_def xor_oct_m_def xor_oct_n_def
        xor_oct_z_def xor_oct_sum_def xor_oct_shift_def fun_eq_iff; blast)
qed

lemma xor_oct_boolean_ac:
  "((a::bool) \<noteq> b) \<noteq> c \<longleftrightarrow> a \<noteq> (b \<noteq> c)"
  "(a \<noteq> b) \<longleftrightarrow> (b \<noteq> a)"
  "(a \<noteq> (b \<noteq> c)) \<longleftrightarrow> (b \<noteq> (a \<noteq> c))"
  "(a \<noteq> (a \<noteq> c)) \<longleftrightarrow> c"
  by auto

lemma xor_oct_four_step_components:
  fixes a b c d e f :: xor_oct_plane
  assumes relation: "\<And>i. (a i \<noteq> c i) = b (i - 1)"
  defines "s1 \<equiv> xor_oct_step ((a,b,c),(d,e,f))"
  shows "fst (xor_oct_step (xor_oct_step (xor_oct_step s1))) =
    xor_oct_sum (xor_oct_sum (fst (xor_oct_step s1))
      (xor_oct_z (fst (xor_oct_step s1))))
      (xor_oct_sum (xor_oct_z (xor_oct_z (fst (xor_oct_step s1))))
        (xor_oct_sum (xor_oct_z (fst s1))
          (xor_oct_sum (xor_oct_z (xor_oct_z (fst s1)))
            (xor_oct_z (xor_oct_z (a,b,c))))))"
proof -
  have rep: "a = (\<lambda>i. b (i - 1) \<noteq> c i)"
    using relation by (intro ext) blast
  show ?thesis
    by (simp only: rep s1_def xor_oct_step_def xor_oct_d_def xor_oct_m_def
        xor_oct_n_def xor_oct_z_def xor_oct_sum_def xor_oct_shift_def
        case_prod_conv fst_conv prod.inject fun_eq_iff xor_oct_boolean_ac; simp)
qed

text \<open>
The cancellation lemma below connects an independently issued reflection
and disjoint source blocks to the claimed two-step translation. Its premises
are explicit so a finite-precision source observation cannot serve as an
unbounded reflection certificate.
\<close>

definition xor_oct_step3 :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_oct_step3 reflect x = x XOR (3 * reflect x)"

lemma xor_oct_three_disjoint_shift:
  fixes u :: nat
  assumes "(u AND (8 * u)) = 0"
  shows "u XOR (9 * u) = 8 * u"
proof -
  have "9 * u = u + 8 * u" by (simp add: algebra_simps)
  also have "... = u XOR (8 * u)" using assms by (rule disjunctive_add_eq_xor)
  finally have sum: "9 * u = u XOR (8 * u)" .
  have cancel: "u XOR (u XOR (8 * u)) = 8 * u"
    by (rule bit_eqI) (auto simp: bit_xor_iff)
  show ?thesis unfolding sum by (rule cancel)
qed

lemma xor_oct_three_translation:
  fixes reflect :: "nat \<Rightarrow> nat"
  assumes reflected_source: "reflect x = source"
    and reflected_next:
      "3 * reflect (x XOR (3 * source)) = (9 * motif) XOR (3 * source)"
    and source_shape: "x = motif"
    and no_overlap: "(motif XOR (9 * motif)) = shifted"
  shows "xor_oct_step3 reflect (xor_oct_step3 reflect x) = shifted"
proof -
  have cancel: "(motif XOR (3 * source)) XOR ((9 * motif) XOR (3 * source)) =
      motif XOR (9 * motif)"
    by (rule bit_eqI) (auto simp: bit_xor_iff)
  show ?thesis using assms cancel by (simp only: xor_oct_step3_def)
qed

lemma xor_oct_three_startup:
  assumes "reflect 1 = 1" "reflect 2 = 2" "reflect 4 = 4"
  shows "xor_oct_step3 reflect 1 = 2"
    and "xor_oct_step3 reflect 2 = 4"
    and "xor_oct_step3 reflect 4 = 8"
  using assms by (simp_all add: xor_oct_step3_def)

definition xor_oct_carry3 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_oct_carry3 d c = (3 * d + c) div 8"

lemma xor_oct_three_carry_cell:
  assumes "d < 8" "c < 3"
  shows "xor_oct_carry3 d c =
    (if d < 2 then 0
     else if d = 2 then (if c = 2 then 1 else 0)
     else if d < 5 then 1
     else if d = 5 then (if c = 0 then 1 else 2)
     else 2)"
proof -
  have digits: "d = 0 \<or> d = 1 \<or> d = 2 \<or> d = 3 \<or> d = 4 \<or> d = 5 \<or> d = 6 \<or> d = 7"
    using assms by presburger
  have carries: "c = 0 \<or> c = 1 \<or> c = 2"
    using assms by presburger
  show ?thesis using digits carries by (elim disjE; simp add: xor_oct_carry3_def)
qed

lemma xor_oct_three_carry_pair:
  assumes "c < 3"
  shows "xor_oct_carry3 2 (xor_oct_carry3 5 c) = (if c = 0 then 0 else 1)"
    and "xor_oct_carry3 5 (xor_oct_carry3 2 c) = (if c = 2 then 2 else 1)"
proof -
  have carries: "c = 0 \<or> c = 1 \<or> c = 2"
    using assms by presburger
  show "xor_oct_carry3 2 (xor_oct_carry3 5 c) = (if c = 0 then 0 else 1)"
    using carries by (elim disjE; simp add: xor_oct_carry3_def)
  show "xor_oct_carry3 5 (xor_oct_carry3 2 c) = (if c = 2 then 2 else 1)"
    using carries by (elim disjE; simp add: xor_oct_carry3_def)
qed

ML \<open>
  val checked = @{thms xor_oct_rotor_cubic xor_oct_sector_components xor_oct_four_step_components
    xor_oct_three_disjoint_shift
    xor_oct_three_translation
    xor_oct_three_startup xor_oct_three_carry_cell xor_oct_three_carry_pair};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Octal XOR arithmetic depends on an untrusted proof";
\<close>

end
