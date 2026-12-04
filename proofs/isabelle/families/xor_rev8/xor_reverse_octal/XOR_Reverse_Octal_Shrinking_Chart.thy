theory XOR_Reverse_Octal_Shrinking_Chart
  imports XOR_Reverse_Octal_Fixed_Chart XOR_Reverse_Octal_Padded
begin

unbundle bit_operations_syntax

text \<open>The shrinking chart composes source-linear masks. Its evaluator is
the parity of the selected source bits. Boundary admission supplies the
canonical width for every composition step.\<close>

type_synonym xor_masks = "(nat \<Rightarrow> nat) \<times> (nat \<Rightarrow> nat) \<times> (nat \<Rightarrow> nat)"
type_synonym xor_planes = "(nat \<Rightarrow> bool) \<times> (nat \<Rightarrow> bool) \<times> (nat \<Rightarrow> bool)"

definition xor_shrinking_physical_digit ::
    "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "xor_shrinking_physical_digit w d i = d i XOR
    ((2 * d (w-1-i) + (if i=0 then 0 else d (w-i) div 4)) mod 8)"

lemma xor_shrinking_physical_bits:
  assumes bounded: "\<And>j. d j < 8"
  shows "bit (xor_shrinking_physical_digit w d i) 0 =
      (bit (d i) 0 \<noteq> (if i=0 then False else bit (d (w-i)) 2))"
    and "bit (xor_shrinking_physical_digit w d i) 1 =
      (bit (d i) 1 \<noteq> bit (d (w-1-i)) 0)"
    and "bit (xor_shrinking_physical_digit w d i) 2 =
      (bit (d i) 2 \<noteq> bit (d (w-1-i)) 1)"
proof -
  let ?c = "if i=0 then 0 else d (w-i) div 4"
  have carry: "?c < 2"
    using xor_oct_high_bit_is_carry(1)[OF bounded, of "w-i"] by simp
  have carry_bit: "(?c = 1) = (if i=0 then False else bit (d (w-i)) 2)"
    using xor_oct_high_bit_is_carry(2)[OF bounded, of "w-i"] by simp
  show "bit (xor_shrinking_physical_digit w d i) 0 =
      (bit (d i) 0 \<noteq> (if i=0 then False else bit (d (w-i)) 2))"
    using xor_oct_double_cell(2)[OF bounded bounded carry, of i "w-1-i"]
      carry_bit by (simp add: xor_shrinking_physical_digit_def)
  show "bit (xor_shrinking_physical_digit w d i) 1 =
      (bit (d i) 1 \<noteq> bit (d (w-1-i)) 0)"
    using xor_oct_double_cell(3)[OF bounded bounded carry, of i "w-1-i"]
    by (simp add: xor_shrinking_physical_digit_def)
  show "bit (xor_shrinking_physical_digit w d i) 2 =
      (bit (d i) 2 \<noteq> bit (d (w-1-i)) 1)"
    using xor_oct_double_cell(4)[OF bounded bounded carry, of i "w-1-i"]
    by (simp add: xor_shrinking_physical_digit_def)
qed

definition xor_shrinking_masks :: "nat \<Rightarrow> xor_masks \<Rightarrow> xor_masks" where
  "xor_shrinking_masks w p =
    (case p of (a,b,c) \<Rightarrow>
      ((\<lambda>i. a i XOR (if i=0 then 0 else c (w-i))),
       (\<lambda>i. b i XOR a (w-1-i)),
       (\<lambda>i. c i XOR b (w-1-i))))"

definition xor_shrinking_planes :: "nat \<Rightarrow> xor_planes \<Rightarrow> xor_planes" where
  "xor_shrinking_planes w p =
    (case p of (a,b,c) \<Rightarrow>
      ((\<lambda>i. a i \<noteq> (if i=0 then False else c (w-i))),
       (\<lambda>i. b i \<noteq> a (w-1-i)),
       (\<lambda>i. c i \<noteq> b (w-1-i))))"

definition xor_eval_masks :: "(nat \<Rightarrow> bool) \<Rightarrow> xor_masks \<Rightarrow> xor_planes" where
  "xor_eval_masks e p =
    (case p of (a,b,c) \<Rightarrow> (e \<circ> a, e \<circ> b, e \<circ> c))"

lemma xor_shrinking_masks_refine_planes:
  assumes zero: "e 0 = False"
    and linear: "\<And>x y. e (x XOR y) = (e x \<noteq> e y)"
  shows "xor_eval_masks e (xor_shrinking_masks w p) =
    xor_shrinking_planes w (xor_eval_masks e p)"
  using assms
  by (cases p; auto simp: xor_shrinking_masks_def xor_shrinking_planes_def
      xor_eval_masks_def fun_eq_iff split: prod.splits)

fun xor_shrinking_masks_run :: "nat list \<Rightarrow> xor_masks \<Rightarrow> xor_masks" where
  "xor_shrinking_masks_run [] p = p"
| "xor_shrinking_masks_run (w # ws) p =
    xor_shrinking_masks_run ws (xor_shrinking_masks w p)"

fun xor_shrinking_planes_run :: "nat list \<Rightarrow> xor_planes \<Rightarrow> xor_planes" where
  "xor_shrinking_planes_run [] p = p"
| "xor_shrinking_planes_run (w # ws) p =
    xor_shrinking_planes_run ws (xor_shrinking_planes w p)"

theorem xor_shrinking_masks_run_refinement:
  assumes "e 0 = False" "\<And>x y. e (x XOR y) = (e x \<noteq> e y)"
  shows "xor_eval_masks e (xor_shrinking_masks_run widths p) =
    xor_shrinking_planes_run widths (xor_eval_masks e p)"
  using assms by (induction widths arbitrary: p)
    (simp_all add: xor_shrinking_masks_refine_planes)

lemma xor_shrinking_top_guard:
  assumes "2 \<le> w" "e (c 0) = False"
    "e (a (w-1) XOR c 1) = False"
    "e (b (w-1) XOR a 0) = False"
    "e (c (w-1) XOR b 0) = False"
  shows "e (c 0) = False"
    and "e (fst (xor_shrinking_masks w (a,b,c)) (w-1)) = False"
    and "e (fst (snd (xor_shrinking_masks w (a,b,c))) (w-1)) = False"
    and "e (snd (snd (xor_shrinking_masks w (a,b,c))) (w-1)) = False"
  using assms by (simp_all add: xor_shrinking_masks_def)

lemma xor_shrinking_trim_and_reflect:
  assumes "last digits = 0" "digits \<noteq> []"
  shows "xor_oct_trim digits = xor_oct_trim (butlast digits)"
    and "xor_oct_next_reflection digits =
      xor_oct_next_reflection (butlast digits)"
proof -
  have split: "digits = butlast digits @ [0]"
    using assms by (metis append_butlast_last_id)
  have "xor_oct_trim digits = xor_oct_trim (butlast digits @ [0])"
    by (rule arg_cong[OF split])
  also have "... = xor_oct_trim (butlast digits)"
    by (simp add: xor_oct_trim_append xor_oct_trim_def)
  finally show "xor_oct_trim digits = xor_oct_trim (butlast digits)" .
  then show "xor_oct_next_reflection digits =
      xor_oct_next_reflection (butlast digits)"
    by (simp add: xor_oct_next_reflection_def)
qed

ML \<open>
  val checked = @{thms xor_shrinking_physical_bits xor_shrinking_masks_refine_planes
    xor_shrinking_masks_run_refinement xor_shrinking_top_guard
    xor_shrinking_trim_and_reflect};
  val _ = if null (Thm_Deps.all_oracles checked) andalso
    not (Thm_Deps.has_skip_proof checked) then ()
    else error "Shrinking source chart is unchecked";
\<close>

end
