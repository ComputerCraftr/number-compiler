theory Ordered_Hermite_Word
  imports Main
begin

text \<open>Three coefficients at \(z=-1+X\). Projection to two coefficients
for the octal reader discards the quadratic coefficient. Reduction modulo 16
commutes with the sums and products in both readouts.\<close>

type_synonym ordered_word_jet = "int \<times> int \<times> int"

definition word_jet_add ::
    "ordered_word_jet \<Rightarrow> ordered_word_jet \<Rightarrow> ordered_word_jet" where
  "word_jet_add a b =
    (fst a + fst b, fst (snd a) + fst (snd b), snd (snd a) + snd (snd b))"

definition word_jet_mul ::
    "ordered_word_jet \<Rightarrow> ordered_word_jet \<Rightarrow> ordered_word_jet" where
  "word_jet_mul a b =
    (fst a * fst b,
     fst a * fst (snd b) + fst (snd a) * fst b,
     fst a * snd (snd b) + fst (snd a) * fst (snd b) + snd (snd a) * fst b)"

lemma word_jet_mul_assoc:
  "word_jet_mul (word_jet_mul a b) c = word_jet_mul a (word_jet_mul b c)"
  by (simp add: word_jet_mul_def algebra_simps)

lemma word_jet_mul_add:
  "word_jet_mul a (word_jet_add b c) =
    word_jet_add (word_jet_mul a b) (word_jet_mul a c)"
  by (simp add: word_jet_mul_def word_jet_add_def algebra_simps)

lemma word_jet_add_assoc:
  "word_jet_add (word_jet_add a b) c = word_jet_add a (word_jet_add b c)"
  by (simp add: word_jet_add_def algebra_simps)

definition word_jet_mod16 :: "ordered_word_jet \<Rightarrow> ordered_word_jet" where
  "word_jet_mod16 a = (fst a mod 16, fst (snd a) mod 16, snd (snd a) mod 16)"

lemma word_jet_mod16_add:
  "word_jet_mod16 (word_jet_add (word_jet_mod16 a) (word_jet_mod16 b)) =
    word_jet_mod16 (word_jet_add a b)"
  by (simp add: word_jet_mod16_def word_jet_add_def mod_simps)

lemma word_jet_mod16_mul:
  "word_jet_mod16 (word_jet_mul (word_jet_mod16 a) (word_jet_mod16 b)) =
    word_jet_mod16 (word_jet_mul a b)"
  unfolding word_jet_mod16_def word_jet_mul_def
  by (simp only: fst_conv snd_conv prod.inject;
      intro conjI mod_add_cong mod_mult_cong; simp)

fun word_jet_shift :: "nat \<Rightarrow> ordered_word_jet" where
  "word_jet_shift 0 = (1,0,0)"
| "word_jet_shift (Suc n) = word_jet_mul (-1,1,0) (word_jet_shift n)"

fun ordered_word_hermite :: "int list \<Rightarrow> ordered_word_jet" where
  "ordered_word_hermite [] = (0,0,0)"
| "ordered_word_hermite (d # ds) =
    word_jet_add (d,0,0) (word_jet_mul (-1,1,0) (ordered_word_hermite ds))"

lemma word_jet_shift_add:
  "word_jet_shift (a+b) = word_jet_mul (word_jet_shift a) (word_jet_shift b)"
proof (induction a)
  case 0
  then show ?case by (cases "word_jet_shift b") (simp add: word_jet_mul_def)
next
  case (Suc a)
  then show ?case by (simp only: add_Suc word_jet_shift.simps word_jet_mul_assoc)
qed

theorem ordered_word_hermite_append:
  "ordered_word_hermite (a @ b) = word_jet_add (ordered_word_hermite a)
    (word_jet_mul (word_jet_shift (length a)) (ordered_word_hermite b))"
proof (induction a)
  case Nil
  then show ?case by (cases "ordered_word_hermite b")
    (simp add: word_jet_add_def word_jet_mul_def)
next
  case (Cons d a)
  show ?case by (simp only: append_Cons ordered_word_hermite.simps Cons.IH
      word_jet_mul_add word_jet_add_assoc word_jet_mul_assoc word_jet_shift.simps
      length_Cons)
qed

lemma ordered_word_hermite_zero:
  "ordered_word_hermite (replicate n 0) = (0,0,0)"
  by (induction n) (simp_all add: word_jet_add_def word_jet_mul_def)

lemma ordered_word_hermite_padding:
  "ordered_word_hermite (word @ replicate n 0) = ordered_word_hermite word"
  by (cases "ordered_word_hermite word")
    (simp add: ordered_word_hermite_append ordered_word_hermite_zero
      word_jet_mul_def word_jet_add_def)

fun ordered_word_repeat :: "nat \<Rightarrow> int list \<Rightarrow> int list" where
  "ordered_word_repeat 0 word = []"
| "ordered_word_repeat (Suc n) word = word @ ordered_word_repeat n word"

lemma ordered_word_repeat_add:
  "ordered_word_repeat (a+b) word = ordered_word_repeat a word @ ordered_word_repeat b word"
  by (induction a) simp_all

corollary ordered_word_hermite_repeat_join:
  "ordered_word_hermite (ordered_word_repeat (a+b) word) =
    word_jet_add (ordered_word_hermite (ordered_word_repeat a word))
      (word_jet_mul (word_jet_shift (length (ordered_word_repeat a word)))
        (ordered_word_hermite (ordered_word_repeat b word)))"
  unfolding ordered_word_repeat_add by (rule ordered_word_hermite_append)

ML \<open>
  val checked = @{thms word_jet_mod16_add word_jet_mod16_mul
    word_jet_shift_add ordered_word_hermite_append
    ordered_word_hermite_padding ordered_word_hermite_repeat_join};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Ordered Hermite word proof is unchecked";
\<close>

end
