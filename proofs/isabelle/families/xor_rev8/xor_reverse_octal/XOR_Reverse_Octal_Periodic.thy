theory XOR_Reverse_Octal_Periodic
  imports XOR_Reverse_Octal
begin

text \<open>Width decisions retain both the multiplication carry and the
set of inlets with no emitted digit. Two regions share the physical carry
at their join.\<close>

definition xor_oct_zero_join ::
    "('c \<Rightarrow> 'c) \<times> ('c \<Rightarrow> bool) \<Rightarrow>
      ('c \<Rightarrow> 'c) \<times> ('c \<Rightarrow> bool) \<Rightarrow>
      ('c \<Rightarrow> 'c) \<times> ('c \<Rightarrow> bool)" where
  "xor_oct_zero_join a b =
    (fst b \<circ> fst a, \<lambda>inlet. snd a inlet \<and> snd b (fst a inlet))"

lemma xor_oct_zero_join_associative:
  "xor_oct_zero_join (xor_oct_zero_join a b) c =
    xor_oct_zero_join a (xor_oct_zero_join b c)"
  by (cases a; cases b; cases c)
    (simp add: xor_oct_zero_join_def fun_eq_iff)

lemma xor_oct_zero_join_inlet:
  "snd (xor_oct_zero_join a b) inlet =
    (snd a inlet \<and> snd b (fst a inlet))"
  by (simp add: xor_oct_zero_join_def)

text \<open>The two-cycle is conditioned on an exact source check.  The larger
word is the single physical low-zero extension of the smaller word.\<close>

lemma xor_oct_reverse_low_zero:
  "xor_oct_value (rev (0 # ds)) = xor_oct_value (rev ds)"
  by (simp add: xor_oct_value_append)

theorem xor_oct_three_checked_zero_extension:
  fixes reflect :: "nat \<Rightarrow> nat" and source :: nat
  assumes checked: "3 * reflect source = source XOR (8 * source)"
    and reflection: "reflect (8 * source) = reflect source"
  shows "xor_oct_step3 reflect source = 8 * source"
    and "xor_oct_step3 reflect (8 * source) = source"
proof -
  have first: "source XOR (source XOR (8 * source)) = 8 * source"
    by (rule bit_eqI) (auto simp: bit_xor_iff)
  have second: "(8 * source) XOR (source XOR (8 * source)) = source"
    by (rule bit_eqI) (auto simp: bit_xor_iff)
  show "xor_oct_step3 reflect source = 8 * source"
    using checked first by (simp only: xor_oct_step3_def)
  show "xor_oct_step3 reflect (8 * source) = source"
    using checked reflection second by (simp only: xor_oct_step3_def)
qed

fun xor_oct_three_iterate :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_oct_three_iterate reflect 0 source = source"
| "xor_oct_three_iterate reflect (Suc n) source =
    xor_oct_step3 reflect (xor_oct_three_iterate reflect n source)"

theorem xor_oct_three_checked_zero_extension_power:
  fixes reflect :: "nat \<Rightarrow> nat" and source :: nat
  assumes checked: "3 * reflect source = source XOR (8 * source)"
    and reflection: "reflect (8 * source) = reflect source"
  shows "xor_oct_three_iterate reflect n source =
    (if even n then source else 8 * source)"
  using xor_oct_three_checked_zero_extension[OF checked reflection]
  by (induction n) auto

ML \<open>
  val checked = @{thms xor_oct_zero_join_associative xor_oct_zero_join_inlet
    xor_oct_reverse_low_zero xor_oct_three_checked_zero_extension
    xor_oct_three_checked_zero_extension_power};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Octal two-cycle proof is unchecked";
\<close>

end
