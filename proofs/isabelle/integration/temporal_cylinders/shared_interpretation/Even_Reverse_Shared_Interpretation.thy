theory Even_Reverse_Shared_Interpretation
  imports Radix_Ordered_Affine.Radix_Ordered_Affine
    Shared_Carry_Dynamics.Decimal_Block_Action
    Even_Reverse_Six_Cap.Even_Reverse_Six_Cap
    Even_Radix_Finite_Word.Even_Radix_Finite_Word
    Temporal_Clock_Jumps.Temporal_Clock_Jumps
    XOR_Reverse_Octal_Issuer_Check.XOR_Reverse_Octal_Issuer_Check
begin

text \<open>Leaf-local interpretations of the existing base-six fold, shared
finite-word scan, signed ordered affine action and the octal floor bridge.
This does not identify an executable route or extend either source domain.\<close>

lemma shared_six_lsd_word_value:
  "six_lsd_value xs = even_word_value 6 xs"
  by (induction xs) simp_all

lemma shared_six_msd_word_value:
  "six_msd_value xs = even_word_value 6 (rev xs)"
  by (simp add: six_msd_value_def shared_six_lsd_word_value)

lemma shared_six_scan_is_fold:
  "even_owner_reverse_scan 6 a xs = foldl (\<lambda>v d. 6*v+d) a xs"
  by (induction xs arbitrary: a) (simp_all add: mult.commute)

lemma shared_six_fold_contract:
  "foldl (\<lambda>v d. 6*v+d) a xs = a * 6 ^ length xs + even_word_value 6 (rev xs)"
  using even_owner_reverse_scan_value[of 6 a xs]
  by (simp only: shared_six_scan_is_fold)

lemma shared_six_signed_affine:
  "int (six_affine factor block v) =
    apply_effect (int factor, int block) (int v)"
  by (simp add: six_affine_def apply_effect_def)

lemma shared_six_signed_iteration:
  "int ((six_affine factor block ^^ n) v) =
    (apply_effect (int factor, int block) ^^ n) (int v)"
  by (induction n arbitrary: "v")
    (simp_all only: funpow_0 funpow_Suc_right comp_apply shared_six_signed_affine)

lemma shared_six_dyadic_jump:
  "int ((six_affine factor block ^^ (2^k)) v) =
    apply_effect (dyadic_effect k (int factor, int block)) (int v)"
  using shared_six_signed_iteration[where factor=factor and block=block and n="2^k" and v=v]
    dyadic_effect_jump[where k=k and A="(int factor, int block)" and x="int v"]
  by simp

lemma shared_nonnegative_floor_quotient:
  fixes x :: real and q :: nat
  assumes "0 \<le> x" "0 < q"
  shows "nat (floor (x / real q)) = nat (floor x) div q"
  using octal_floor_divide_nat[OF assms]
  by (simp add: nat_div_distrib')

abbreviation shared_lsd_columns where
  "shared_lsd_columns b m incoming digits \<equiv> even_forward_pass b m digits incoming"

lemma shared_decimal_lsd_columns:
  "shared_lsd_columns 10 m incoming digits = decimal_block_run m digits incoming"
  by (induction digits arbitrary: incoming) (simp_all add: Let_def split: prod.splits)

lemma shared_six_binary_repeat:
  "(six_affine a b ^^ (n+n)) = (six_affine (a*a) (b*a+b) ^^ n)"
  using radix_affine_double[where a="a::nat" and b="b::nat" and n=n]
  by (simp only: six_affine_def[abs_def] mult.commute[of b a])

lemma shared_signed_order:
  fixes a b c d x :: int
  shows "apply_effect (then_effect (a,b) (c,d)) x = c * (a * x + b) + d"
  by (simp add: then_effect_def apply_effect_def radix_affine_then)

ML \<open>
  val checked = @{thms shared_six_lsd_word_value shared_six_msd_word_value
    shared_six_scan_is_fold shared_six_fold_contract shared_six_signed_affine
    shared_six_signed_iteration shared_six_dyadic_jump shared_nonnegative_floor_quotient
    shared_decimal_lsd_columns shared_six_binary_repeat shared_signed_order};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted shared leaf interpretation";
\<close>

end
